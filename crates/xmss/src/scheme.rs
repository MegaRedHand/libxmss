//! Key generation, signing and verification.

use crate::hash::{FRAME, Hash, KEYS, MESSAGE_LEN, Message, N, Seed, address, hash_at};
use crate::sponge::Sponge;
use crate::tree::{HEIGHT, PATH_LEN, climb, leaves, level_above, node, subtree_root, surrogate};
use crate::wipe::WipeStack;
use crate::wots::{VALUES_LEN, leaf_from_values, open, randomizer};

/// The secret key keeps the levels of the tree from this one up.
pub const CACHED: u32 = 10;
/// The bytes of a public key: the public parameter, then the root.
pub const PUBLIC_KEY_LEN: usize = 2 * N;
/// The bytes of a signature: leaf index, randomizer, chain values, path.
pub const SIGNATURE_LEN: usize = 4 + N + VALUES_LEN + PATH_LEN;

pub type PublicKey = [u8; PUBLIC_KEY_LEN];
pub type Signature = [u8; SIGNATURE_LEN];

/// The key that signs at the leaf indices below `2^b`.
pub struct SecretKey {
    pub(crate) seed: Seed,
    pub(crate) p: Hash,
    pub(crate) prf: [u8; 32],
    pub(crate) root: Hash,
    pub(crate) b: u32,
    /// The levels of the tree from `min(CACHED, b)` up.
    pub(crate) upper: Vec<Vec<Hash>>,
}

/// The level from which a key over `2^b` leaf indices keeps the tree.
pub(crate) fn cached(b: u32) -> u32 {
    if b < CACHED { b } else { CACHED }
}

/// The public parameter and the randomizer's secret.
pub(crate) fn key_values(seed: &Seed, b: u32) -> (Hash, [u8; 32]) {
    // "leanXMSS", four zero bytes, then the first leaf index, 0.
    let tag = [
        0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0, 0, 0, 0, 0, 0, 0, 0,
    ];
    let last = ((1u64 << b) - 1) as u32;
    let out: [u8; N + 32] = Sponge::new()
        .absorb(&tag)
        .absorb(&last.to_be_bytes())
        .absorb(&address(KEYS, 0, 0, 0))
        .absorb(seed)
        .shake256();
    let mut prf = [0; 32];
    prf.copy_from_slice(&out[N..N + 32]);
    (hash_at(&out, 0), prf)
}

/// A level of one node.
#[allow(clippy::vec_init_then_push)]
fn single(node: Hash) -> Vec<Hash> {
    let mut level = Vec::new();
    level.push(node);
    level
}

/// The nodes of level `min(CACHED, b)` over the leaf indices below `2^b`.
fn kept_level(p: &Hash, seed: &Seed, b: u32) -> Vec<Hash> {
    let c = cached(b);
    let mut level = Vec::new();
    let mut j = 0;
    while j < 1u32 << (b - c) {
        level.push(subtree_root(p, seed, c, j));
        j += 1;
    }
    level
}

/// The levels of the tree from `min(CACHED, b)` up, from the first of them.
fn upper_levels(p: &Hash, seed: &Seed, b: u32, kept: Vec<Hash>) -> Vec<Vec<Hash>> {
    let mut level = kept;
    let mut upper = Vec::new();
    let mut z = cached(b);
    while z < b {
        z += 1;
        let above = level_above(p, z, 0, &level);
        upper.push(level);
        level = above;
    }
    while z < HEIGHT {
        let s = surrogate(p, seed, z);
        z += 1;
        let up = node(p, z, 0, &level[0], &s);
        level.push(s);
        upper.push(level);
        level = single(up);
    }
    upper.push(level);
    upper
}

/// The key of `seed` over the leaf indices below `2^b`, from the nodes of level `min(CACHED, b)`.
pub(crate) fn assemble(
    seed: &Seed,
    b: u32,
    p: Hash,
    prf: [u8; 32],
    kept: Vec<Hash>,
) -> (PublicKey, SecretKey) {
    let upper = upper_levels(&p, seed, b, kept);
    let root = upper[(HEIGHT - cached(b)) as usize][0];
    let mut public = [0; PUBLIC_KEY_LEN];
    public[..N].copy_from_slice(&p);
    public[N..].copy_from_slice(&root);
    let secret = SecretKey {
        seed: *seed,
        p,
        prf,
        root,
        b,
        upper,
    };
    (public, secret)
}

/// The key of `seed` over the leaf indices below `2^b`, `None` if `b > 32`.
///
/// Never call this twice with one seed, not even with two different `b`. It hashes `2^b` one-time
/// keys, about 265 permutations each.
pub fn keygen(seed: &Seed, b: u32) -> Option<(PublicKey, SecretKey)> {
    let _wipe = WipeStack;
    make_key(seed, b)
}

#[inline(never)]
fn make_key(seed: &Seed, b: u32) -> Option<(PublicKey, SecretKey)> {
    if b > HEIGHT {
        return None;
    }
    let (p, prf) = key_values(seed, b);
    let kept = kept_level(&p, seed, b);
    Some(assemble(seed, b, p, prf, kept))
}

/// The siblings of the nodes above leaf `e`.
fn path(key: &SecretKey, e: u32) -> [u8; PATH_LEN] {
    let c = cached(key.b);
    let first = (e >> c) << c;
    let mut out = [0; PATH_LEN];
    let mut level = leaves(&key.p, &key.seed, first, 1 << c);
    let mut z = 0;
    while z < c {
        let sibling = level[(((e >> z) ^ 1) - (first >> z)) as usize];
        let at = z as usize * N;
        out[at..at + N].copy_from_slice(&sibling);
        z += 1;
        level = level_above(&key.p, z, first >> z, &level);
    }
    while z < HEIGHT {
        let sibling = key.upper[(z - c) as usize][((e >> z) ^ 1) as usize];
        let at = z as usize * N;
        out[at..at + N].copy_from_slice(&sibling);
        z += 1;
    }
    out
}

/// The signature of `m` at leaf index `e`, `None` if the key does not hold `e` or if no randomizer is
/// found in `2^32` attempts. The same key, message and leaf index always give the same signature.
///
/// Never sign two different messages at one leaf index.
pub fn sign(key: &SecretKey, e: u32, m: &Message) -> Option<Signature> {
    let _wipe = WipeStack;
    signature(key, e, m)
}

#[inline(never)]
fn signature(key: &SecretKey, e: u32, m: &Message) -> Option<Signature> {
    if e as u64 >= 1u64 << key.b {
        return None;
    }
    let first: Hash = Sponge::new()
        .absorb(&key.prf)
        .absorb(&key.p)
        .absorb(&FRAME)
        .absorb(m)
        .absorb(&e.to_be_bytes())
        .keccak256();
    // Not `?`, whose two library functions Aeneas has no model of.
    #[allow(clippy::question_mark)]
    let (r, x) = match randomizer(&key.p, &key.root, e, m, first) {
        None => return None,
        Some(found) => found,
    };
    let mut out = [0; SIGNATURE_LEN];
    out[..4].copy_from_slice(&e.to_be_bytes());
    out[4..4 + N].copy_from_slice(&r);
    out[4 + N..4 + N + VALUES_LEN].copy_from_slice(&open(&key.p, &key.seed, e, &x));
    out[4 + N + VALUES_LEN..].copy_from_slice(&path(key, e));
    Some(out)
}

/// Whether `signature` is a signature of `m` under `public`. Byte strings of a wrong length are
/// rejected.
pub fn verify(public: &[u8], m: &[u8], signature: &[u8]) -> bool {
    if public.len() != PUBLIC_KEY_LEN || m.len() != MESSAGE_LEN || signature.len() != SIGNATURE_LEN
    {
        return false;
    }
    let p = hash_at(public, 0);
    let root = hash_at(public, N);
    let mut message = [0; MESSAGE_LEN];
    message.copy_from_slice(m);
    let mut index = [0; 4];
    index.copy_from_slice(&signature[..4]);
    let e = u32::from_be_bytes(index);
    let r = hash_at(signature, 4);
    let mut values = [0; VALUES_LEN];
    values.copy_from_slice(&signature[4 + N..4 + N + VALUES_LEN]);
    let mut path = [0; PATH_LEN];
    path.copy_from_slice(&signature[4 + N + VALUES_LEN..]);
    match leaf_from_values(&p, &root, e, &message, &r, &values) {
        None => false,
        Some(leaf) => climb(&p, leaf, e, &path) == root,
    }
}
