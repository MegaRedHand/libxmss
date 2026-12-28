//! leanVRF's hashing on `S::WIDTH` states at once. Every value is five 64-bit words.

use crate::hash::Seed;
use crate::kernels::{Lane, permute, permute_first};
use crate::lanes::seed_words;

/// The bytes of a secret, a leaf, a node or a root.
pub const VALUE_LEN: usize = 40;
pub type Value = [u8; VALUE_LEN];

/// A SHAKE256 output gives the secrets of `2^BATCH_LOG` slots, in order.
pub const BATCH_LOG: u32 = 10;
pub const BATCH: usize = 1024;

type Words<S> = [S; 5];

const RATE_WORDS: usize = 17;
/// SHAKE256's padding: its first byte, after an input of whole words, and its last one.
const FIRST: u64 = 0x1f;
const LAST: u64 = 0x80 << 56;

fn words_of(x: &Value) -> [u64; 5] {
    let mut out = [0; 5];
    let mut i = 0;
    while i < 5 {
        let at = 8 * i;
        out[i] = u64::from_le_bytes([
            x[at],
            x[at + 1],
            x[at + 2],
            x[at + 3],
            x[at + 4],
            x[at + 5],
            x[at + 6],
            x[at + 7],
        ]);
        i += 1;
    }
    out
}

fn value_of(x: &[u64; 5]) -> Value {
    let mut out = [0; VALUE_LEN];
    let mut i = 0;
    while i < 5 {
        out[8 * i..8 * i + 8].copy_from_slice(&x[i].to_le_bytes());
        i += 1;
    }
    out
}

#[inline(always)]
fn lane<S: Lane>(v: &Words<S>, k: usize) -> [u64; 5] {
    [
        v[0].get(k),
        v[1].get(k),
        v[2].get(k),
        v[3].get(k),
        v[4].get(k),
    ]
}

/// `x`, whose lane `k` is `x[k]`.
#[inline(always)]
fn load<S: Lane>(x: &[[u64; 5]; 8]) -> Words<S> {
    let mut out = [S::splat(0); 5];
    let mut i = 0;
    while i < 5 {
        let mut word = [0; 8];
        let mut k = 0;
        while k < S::WIDTH {
            word[k] = x[k][i];
            k += 1;
        }
        out[i] = S::load(&word, 0);
        i += 1;
    }
    out
}

/// `first + k` in lane `k`.
#[inline(always)]
fn consecutive<S: Lane>(first: u64) -> S {
    let mut x = [0; 8];
    let mut k = 0;
    while k < S::WIDTH {
        x[k] = first + k as u64;
        k += 1;
    }
    S::load(&x, 0)
}

/// The leaves of `slots`: SHAKE256 of `"VRF_LEAF"`, the secret and the slot, 56 bytes.
#[inline(always)]
fn leaves<S: Lane>(secret: &Words<S>, slots: S) -> Words<S> {
    let mut a = [S::splat(0); 25];
    a[0] = S::splat(u64::from_le_bytes(*b"VRF_LEAF"));
    a[1] = secret[0];
    a[2] = secret[1];
    a[3] = secret[2];
    a[4] = secret[3];
    a[5] = secret[4];
    a[6] = slots;
    a[7] = S::splat(FIRST);
    a[16] = S::splat(LAST);
    permute_first(&a)
}

/// The nodes above `left` and `right`: SHAKE256 of the two, 80 bytes.
#[inline(always)]
fn nodes<S: Lane>(left: &Words<S>, right: &Words<S>) -> Words<S> {
    let mut a = [S::splat(0); 25];
    a[0] = left[0];
    a[1] = left[1];
    a[2] = left[2];
    a[3] = left[3];
    a[4] = left[4];
    a[5] = right[0];
    a[6] = right[1];
    a[7] = right[2];
    a[8] = right[3];
    a[9] = right[4];
    a[10] = S::splat(FIRST);
    a[16] = S::splat(LAST);
    permute_first(&a)
}

/// The secrets of `S::WIDTH` batches, which SHAKE256 gives in order, of `"VRF_SECRET"`, the seed and the
/// batch, 50 bytes.
struct Secrets<S> {
    state: [S; 25],
    /// The words of the state's block that were read.
    at: usize,
}

#[inline(always)]
fn secrets<S: Lane>(seed: &[u64; 4], batches: S) -> Secrets<S> {
    let mut a = [S::splat(0); 25];
    a[0] = S::splat(u64::from_le_bytes(*b"VRF_SECR"));
    a[1] = S::splat(u16::from_le_bytes(*b"ET") as u64 | (seed[0] << 16));
    a[2] = S::splat((seed[0] >> 48) | (seed[1] << 16));
    a[3] = S::splat((seed[1] >> 48) | (seed[2] << 16));
    a[4] = S::splat((seed[2] >> 48) | (seed[3] << 16));
    a[5] = S::xor(S::splat(seed[3] >> 48), S::shl(batches, 16));
    a[6] = S::xor(S::shr(batches, 48), S::splat(FIRST << 16));
    a[16] = S::splat(LAST);
    Secrets {
        state: a,
        at: RATE_WORDS,
    }
}

/// The next secret of each batch.
#[inline(always)]
fn next<S: Lane>(secrets: &mut Secrets<S>) -> Words<S> {
    let mut out = [S::splat(0); 5];
    let mut i = 0;
    while i < 5 {
        if secrets.at == RATE_WORDS {
            secrets.state = permute(&secrets.state);
            secrets.at = 0;
        }
        out[i] = secrets.state[secrets.at];
        secrets.at += 1;
        i += 1;
    }
    out
}

/// The nodes above all the slots of the batches `first..first + S::WIDTH`.
///
/// `stack[z]` holds the last node of height `z` that still waits for its right sibling, so this needs no more
/// memory than a cache holds.
#[inline(always)]
pub fn roots<S: Lane>(seed: &Seed, first: u64) -> [Value; 8] {
    let batches = consecutive::<S>(first);
    let base = S::shl(batches, BATCH_LOG);
    let mut secrets = secrets(&seed_words(seed), batches);
    let mut stack = [[S::splat(0); 5]; BATCH_LOG as usize + 1];
    let mut j = 0;
    while j < BATCH {
        let secret = next(&mut secrets);
        let mut v = leaves(&secret, S::xor(base, S::splat(j as u64)));
        let mut z = 0;
        while (j >> z) & 1 == 1 {
            v = nodes(&stack[z], &v);
            z += 1;
        }
        stack[z] = v;
        j += 1;
    }
    let mut out = [[0; VALUE_LEN]; 8];
    let mut k = 0;
    while k < S::WIDTH {
        out[k] = value_of(&lane(&stack[BATCH_LOG as usize], k));
        k += 1;
    }
    out
}

/// The leaves of `count` slots from slot `skip` of batch `batch` on, and the secret of the one numbered
/// `wanted` among them. All are in the batch. The secrets, which depend on each other, are made on `T`.
#[inline(always)]
pub fn leaf_run<S: Lane, T: Lane>(
    seed: &Seed,
    batch: u64,
    skip: usize,
    count: usize,
    wanted: usize,
) -> (Value, Vec<Value>) {
    let mut stream = secrets(&seed_words(seed), T::splat(batch));
    let mut own = [[0; 5]; BATCH];
    let mut j = 0;
    while j < skip + count {
        own[j] = lane(&next(&mut stream), 0);
        j += 1;
    }
    let first = (batch << BATCH_LOG) + skip as u64;
    let mut out = Vec::new();
    let mut j = 0;
    while j < count {
        let mut x = [[0; 5]; 8];
        let mut k = 0;
        while k < S::WIDTH && k < count - j {
            x[k] = own[skip + j + k];
            k += 1;
        }
        let v = leaves(&load(&x), consecutive::<S>(first + j as u64));
        append(&mut out, &v, count - j);
        j += S::WIDTH;
    }
    (value_of(&own[skip + wanted]), out)
}

/// Appends the first `count` lanes of `v`, or all.
#[inline(always)]
fn append<S: Lane>(out: &mut Vec<Value>, v: &Words<S>, count: usize) {
    let mut k = 0;
    while k < S::WIDTH && k < count {
        out.push(value_of(&lane(v, k)));
        k += 1;
    }
}

/// `below[at + 2 k]` in lane `k`, zero past the end.
#[inline(always)]
fn gather<S: Lane>(below: &[Value], at: usize) -> Words<S> {
    let mut x = [[0; 5]; 8];
    let mut k = 0;
    while k < S::WIDTH && at + 2 * k < below.len() {
        x[k] = words_of(&below[at + 2 * k]);
        k += 1;
    }
    load(&x)
}

/// The nodes above `below`, two by two.
#[inline(always)]
pub fn pairs<S: Lane>(below: &[Value]) -> Vec<Value> {
    let count = below.len() / 2;
    let mut out = Vec::new();
    let mut j = 0;
    while j < count {
        let left = gather::<S>(below, 2 * j);
        let right = gather::<S>(below, 2 * j + 1);
        append(&mut out, &nodes(&left, &right), count - j);
        j += S::WIDTH;
    }
    out
}

/// A proof to verify, in words.
#[derive(Clone, Copy)]
pub struct Claim {
    root: [u64; 5],
    slot: u64,
    /// The secret, then the siblings from the leaf up.
    values: [[u64; 5]; 33],
}

/// The bytes of a proof.
pub const PROOF_LEN: usize = VALUE_LEN * 33;

/// The value at `x[at..]`.
pub(crate) fn value_at(x: &[u8], at: usize) -> Value {
    let mut out = [0; VALUE_LEN];
    out.copy_from_slice(&x[at..at + VALUE_LEN]);
    out
}

impl Claim {
    /// `None` if a length is wrong.
    pub fn new(root: &[u8], slot: u64, proof: &[u8]) -> Option<Claim> {
        if root.len() != VALUE_LEN || proof.len() != PROOF_LEN {
            return None;
        }
        let mut values = [[0; 5]; 33];
        let mut i = 0;
        while i < 33 {
            values[i] = words_of(&value_at(proof, VALUE_LEN * i));
            i += 1;
        }
        Some(Claim {
            root: words_of(&value_at(root, 0)),
            slot,
            values,
        })
    }
}

/// The claim that lane `k` verifies: the first one in the lanes left over.
#[inline(always)]
fn claim_of(claims: &[Claim], k: usize) -> &Claim {
    if k < claims.len() {
        &claims[k]
    } else {
        &claims[0]
    }
}

/// The nodes of height `z + 1` above `v`, the nodes of height `z` on the lanes' paths.
#[inline(always)]
fn climb<S: Lane>(claims: &[Claim], z: usize, v: &Words<S>) -> Words<S> {
    let mut sibling = [[0; 5]; 8];
    let mut keep = [0; 8];
    let mut k = 0;
    while k < S::WIDTH {
        let claim = claim_of(claims, k);
        sibling[k] = claim.values[z + 1];
        keep[k] = if (claim.slot >> z) & 1 == 0 {
            u64::MAX
        } else {
            0
        };
        k += 1;
    }
    let sibling = load::<S>(&sibling);
    let keep = S::load(&keep, 0);
    let mut left = *v;
    let mut right = sibling;
    let mut i = 0;
    while i < 5 {
        // `v` on the left where `keep` is all ones, and on the right where it is zero.
        let x = S::xor(v[i], sibling[i]);
        left[i] = S::chi(v[i], keep, x);
        right[i] = S::chi(sibling[i], keep, x);
        i += 1;
    }
    nodes(&left, &right)
}

/// Whether each of `1..=S::WIDTH` claims holds.
#[inline(always)]
pub fn verify<S: Lane>(claims: &[Claim]) -> [bool; 8] {
    let mut secret = [[0; 5]; 8];
    let mut slots = [0; 8];
    let mut k = 0;
    while k < S::WIDTH {
        let claim = claim_of(claims, k);
        secret[k] = claim.values[0];
        slots[k] = claim.slot;
        k += 1;
    }
    let mut v = leaves(&load::<S>(&secret), S::load(&slots, 0));
    let mut z = 0;
    while z < 32 {
        v = climb(claims, z, &v);
        z += 1;
    }
    let mut out = [false; 8];
    let mut k = 0;
    while k < claims.len() {
        let x = lane(&v, k);
        let y = claims[k].root;
        out[k] = x[0] == y[0] && x[1] == y[1] && x[2] == y[2] && x[3] == y[3] && x[4] == y[4];
        k += 1;
    }
    out
}
