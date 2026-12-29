//! The scheme's hashing on `S::WIDTH` states at once.
//!
//! Values stay in 64-bit words from one hash to the next: nothing goes through bytes. Lane `k` of every
//! function computes what the scalar code computes for its `k`th input.

use crate::hash::{
    CHAIN, FRAME, Hash, MESSAGE_LEN, Message, N, Seed, TREE, WOTS_PK, WOTS_PRF, hash_at,
};
use crate::kernels::{Lane, permute, permute_first, permute_first_of_many};
use crate::scheme::{PUBLIC_KEY_LEN, SIGNATURE_LEN};
use crate::wots::{Digits, V, VALUES_LEN};

/// A hash value: 20 bytes in little-endian words, the last one below `2^32`.
pub type Value<S> = [S; 3];

/// The words of the 12 blocks that hold the chain secrets, and of a leaf's 13-block message.
const SECRET_WORDS: usize = 204;
const LEAF_WORDS: usize = 221;
const RATE_WORDS: usize = 17;

/// SHAKE256's and Keccak-256's last padding byte, in the last word of a block.
const LAST: u64 = 0x80 << 56;

pub fn words_of(x: &Hash) -> [u64; 3] {
    [
        u64::from_le_bytes([x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7]]),
        u64::from_le_bytes([x[8], x[9], x[10], x[11], x[12], x[13], x[14], x[15]]),
        u32::from_le_bytes([x[16], x[17], x[18], x[19]]) as u64,
    ]
}

pub fn hash_of(w: &[u64; 3]) -> Hash {
    let a = w[0].to_le_bytes();
    let b = w[1].to_le_bytes();
    let c = (w[2] as u32).to_le_bytes();
    [
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], b[0], b[1], b[2], b[3], b[4], b[5], b[6],
        b[7], c[0], c[1], c[2], c[3],
    ]
}

/// `x` with its 4 bytes in the opposite order: a big-endian field as the words hold it.
#[inline(always)]
fn swap(x: u32) -> u64 {
    u32::from_be_bytes(x.to_le_bytes()) as u64
}

/// The words of `P` and an address: bytes 0 to 42 of an input, in words 0 to 5. `keypair` and `word3`
/// may differ between lanes, given as big-endian numbers whose bytes are swapped.
#[inline(always)]
fn prefix<S: Lane>(p: &Value<S>, kind: u8, keypair: S, word2: u32, word3: S) -> [S; 6] {
    [
        p[0],
        p[1],
        p[2],
        S::xor(S::splat((kind as u64) << 40), S::shl(keypair, 48)),
        S::xor3(
            S::shr(keypair, 16),
            S::splat((swap(word2)) << 16),
            S::shl(word3, 48),
        ),
        S::shr(word3, 16),
    ]
}

/// The first 20 bytes of the permuted state.
#[inline(always)]
fn hash<S: Lane>(a: &[S; 25]) -> Value<S> {
    let [x, y, z, _, _] = permute_first(a);
    [x, y, low_half(z)]
}

/// [`hash`] for hashes that do not wait for each other.
#[inline(always)]
fn hash_of_many<S: Lane>(a: &[S; 25]) -> Value<S> {
    let [x, y, z, _, _] = permute_first_of_many(a);
    [x, y, low_half(z)]
}

#[inline(always)]
fn low_half<S: Lane>(x: S) -> S {
    S::shr(S::shl(x, 32), 32)
}

/// XORs `v` into the bytes `at..at + 20` of a leaf's message, `at % 8` being 2 or 6.
#[inline(always)]
fn put<S: Lane>(words: &mut [S; LEAF_WORDS], at: usize, v: &Value<S>) {
    let i = at / 8;
    let n = 8 * (at % 8) as u32;
    words[i] = S::xor(words[i], S::shl(v[0], n));
    words[i + 1] = S::xor3(words[i + 1], S::shr(v[0], 64 - n), S::shl(v[1], n));
    words[i + 2] = S::xor3(words[i + 2], S::shr(v[1], 64 - n), S::shl(v[2], n));
    words[i + 3] = S::xor(words[i + 3], S::shr(v[2], 64 - n));
}

/// The bytes `20 i..20 i + 20` of `words`.
#[inline(always)]
fn take<S: Lane>(words: &[S; SECRET_WORDS], i: usize) -> Value<S> {
    let at = 5 * i / 2;
    let a = words[at];
    let b = words[at + 1];
    let c = words[at + 2];
    if i & 1 == 0 {
        [a, b, low_half(c)]
    } else {
        [
            S::xor(S::shr(a, 32), S::shl(b, 32)),
            S::xor(S::shr(b, 32), S::shl(c, 32)),
            S::shr(c, 32),
        ]
    }
}

/// `v` in every lane.
#[inline(always)]
fn splat<S: Lane>(v: &[u64; 3]) -> Value<S> {
    [S::splat(v[0]), S::splat(v[1]), S::splat(v[2])]
}

/// Lane `k` of `v`.
#[inline(always)]
fn lane<S: Lane>(v: &Value<S>, k: usize) -> [u64; 3] {
    [v[0].get(k), v[1].get(k), v[2].get(k)]
}

/// `x`, whose lane `k` is `x[k]`.
#[inline(always)]
fn load<S: Lane>(x: &[[u64; 3]; 8]) -> Value<S> {
    let mut a = [0; 8];
    let mut b = [0; 8];
    let mut c = [0; 8];
    let mut k = 0;
    while k < S::WIDTH {
        a[k] = x[k][0];
        b[k] = x[k][1];
        c[k] = x[k][2];
        k += 1;
    }
    [S::load(&a, 0), S::load(&b, 0), S::load(&c, 0)]
}

/// Consecutive numbers from `first` on, one for each lane, their bytes swapped.
#[inline(always)]
fn consecutive<S: Lane>(first: u32) -> S {
    let mut x = [0; 8];
    let mut k = 0;
    while k < S::WIDTH {
        x[k] = swap(first + k as u32);
        k += 1;
    }
    S::load(&x, 0)
}

/// The state that a step of a chain hashes: `Th(P, ADRS(CHAIN, e, i, j), v)`.
#[inline(always)]
fn chain_block<S: Lane>(p: &Value<S>, e: S, i: S, j: S, v: &Value<S>) -> [S; 25] {
    let zero = S::splat(0);
    let mut a = [zero; 25];
    a[0] = p[0];
    a[1] = p[1];
    a[2] = p[2];
    a[3] = S::xor(S::splat((CHAIN as u64) << 40), S::shl(e, 48));
    a[4] = S::xor3(S::shr(e, 16), S::shl(i, 16), S::shl(j, 48));
    a[5] = S::xor(S::shr(j, 16), S::shl(v[0], 16));
    a[6] = S::xor(S::shr(v[0], 48), S::shl(v[1], 16));
    a[7] = S::xor3(S::shr(v[1], 48), S::shl(v[2], 16), S::splat(1 << 48));
    a[16] = S::splat(LAST);
    a
}

/// A step of a chain.
#[inline(always)]
fn chain_step<S: Lane>(p: &Value<S>, e: S, i: S, j: S, v: &Value<S>) -> Value<S> {
    hash(&chain_block(p, e, i, j, v))
}

/// Bytes `at..at + 8` of `x`, little-endian.
#[inline(always)]
fn word_at(x: &[u8], at: usize) -> u64 {
    u64::from_le_bytes([
        x[at],
        x[at + 1],
        x[at + 2],
        x[at + 3],
        x[at + 4],
        x[at + 5],
        x[at + 6],
        x[at + 7],
    ])
}

/// The words of a seed.
pub fn seed_words(seed: &Seed) -> [u64; 4] {
    [
        word_at(seed, 0),
        word_at(seed, 8),
        word_at(seed, 16),
        word_at(seed, 24),
    ]
}

/// Copies the 17 words of a block of output to block `block` of `out`.
#[inline(always)]
fn squeeze<S: Lane>(a: &[S; 25], out: &mut [S; SECRET_WORDS], block: usize) {
    let mut i = 0;
    while i < RATE_WORDS {
        out[RATE_WORDS * block + i] = a[i];
        i += 1;
    }
}

/// The chain secrets of the keys `e`: SHAKE256 of `P`, the address and the seed, 74 bytes.
#[inline(always)]
fn secrets<S: Lane>(p: &[u64; 3], seed: &[u64; 4], e: S) -> [S; SECRET_WORDS] {
    let zero = S::splat(0);
    let head = prefix(&splat(p), WOTS_PRF, e, 0, zero);
    let mut a = [zero; 25];
    a[0] = head[0];
    a[1] = head[1];
    a[2] = head[2];
    a[3] = head[3];
    a[4] = head[4];
    a[5] = S::splat(seed[0] << 16);
    a[6] = S::splat((seed[0] >> 48) | (seed[1] << 16));
    a[7] = S::splat((seed[1] >> 48) | (seed[2] << 16));
    a[8] = S::splat((seed[2] >> 48) | (seed[3] << 16));
    a[9] = S::splat((seed[3] >> 48) | (0x1f << 16));
    a[16] = S::splat(LAST);
    let mut out = [zero; SECRET_WORDS];
    let mut block = 0;
    while block < 12 {
        a = permute(&a);
        squeeze(&a, &mut out, block);
        block += 1;
    }
    out
}

/// The ends of chains `i` and `i + 1`, from their starts. The two take turns, so that no hash waits for
/// the one before it, and the CPU starts it early.
#[inline(always)]
fn two_chains<S: Lane>(
    p: &[u64; 3],
    e: S,
    i: usize,
    a: Value<S>,
    b: Value<S>,
) -> (Value<S>, Value<S>) {
    let p = splat(p);
    let chain_a = S::splat(swap(i as u32));
    let chain_b = S::splat(swap(i as u32 + 1));
    let mut a = a;
    let mut b = b;
    let mut j = 0u32;
    while j < 3 {
        let position = S::splat(swap(j));
        a = hash_of_many(&chain_block(&p, e, chain_a, position, &a));
        b = hash_of_many(&chain_block(&p, e, chain_b, position, &b));
        j += 1;
    }
    (a, b)
}

/// The padded message of the leaves `e`, with zeros for the chain ends.
#[inline(always)]
fn leaf_message<S: Lane>(p: &Value<S>, e: S) -> [S; LEAF_WORDS] {
    let zero = S::splat(0);
    let head = prefix(p, WOTS_PK, e, 0, zero);
    let mut message = [zero; LEAF_WORDS];
    message[0] = head[0];
    message[1] = head[1];
    message[2] = head[2];
    message[3] = head[3];
    message[4] = head[4];
    message[5] = head[5];
    message[205] = S::splat(1 << 16);
    message[220] = S::splat(LAST);
    message
}

/// `a` with block `block` of `message` XORed into it.
#[inline(always)]
fn absorb<S: Lane>(a: &[S; 25], message: &[S; LEAF_WORDS], block: usize) -> [S; 25] {
    let mut a = *a;
    let mut i = 0;
    while i < RATE_WORDS {
        a[i] = S::xor(a[i], message[RATE_WORDS * block + i]);
        i += 1;
    }
    a
}

/// Keccak-256 of a leaf's padded message.
#[inline(always)]
fn hash_leaf<S: Lane>(message: &[S; LEAF_WORDS]) -> Value<S> {
    let mut a = [S::splat(0); 25];
    let mut block = 0;
    while block < 12 {
        a = permute(&absorb(&a, message, block));
        block += 1;
    }
    hash(&absorb(&a, message, 12))
}

/// The leaves at `S::WIDTH` indices from `first` on.
#[inline(always)]
pub fn leaves<S: Lane>(p: &[u64; 3], seed: &[u64; 4], first: u32) -> Value<S> {
    let e = consecutive::<S>(first);
    let starts = secrets(p, seed, e);
    let mut message = leaf_message(&splat(p), e);
    let mut i = 0;
    while i < V {
        let (a, b) = two_chains(p, e, i, take(&starts, i), take(&starts, i + 1));
        put(&mut message, 42 + N * i, &a);
        put(&mut message, 42 + N * (i + 1), &b);
        i += 2;
    }
    hash_leaf(&message)
}

/// Nodes of level `z`, `Th(P, ADRS(TREE, 0, z, j), left | right)`, `j` with its bytes swapped.
#[inline(always)]
fn nodes<S: Lane>(p: &Value<S>, z: u32, j: S, left: &Value<S>, right: &Value<S>) -> Value<S> {
    let zero = S::splat(0);
    let head = prefix(p, TREE, zero, z, j);
    let mut a = [zero; 25];
    a[0] = head[0];
    a[1] = head[1];
    a[2] = head[2];
    a[3] = head[3];
    a[4] = head[4];
    // `left` is at byte 42 and `right` at byte 62.
    a[5] = S::xor(head[5], S::shl(left[0], 16));
    a[6] = S::xor(S::shr(left[0], 48), S::shl(left[1], 16));
    a[7] = S::xor3(
        S::shr(left[1], 48),
        S::shl(left[2], 16),
        S::shl(right[0], 48),
    );
    a[8] = S::xor(S::shr(right[0], 16), S::shl(right[1], 48));
    a[9] = S::xor(S::shr(right[1], 16), S::shl(right[2], 48));
    a[10] = S::xor(S::shr(right[2], 16), S::splat(1 << 16));
    a[16] = S::splat(LAST);
    hash(&a)
}

/// The levels above up to 1,024 leaves: level `z` from `2048 - (2048 >> z)` on.
pub type Tree = [[u64; 3]; 2048];

/// Where level `z` of a [`Tree`] starts.
#[inline(always)]
pub fn level_start(z: u32) -> usize {
    2048 - (2048 >> z)
}

/// Writes the first `count` lanes of `v` to `tree[at..]`.
#[inline(always)]
fn scatter<S: Lane>(v: &Value<S>, tree: &mut Tree, at: usize, count: usize) {
    let mut k = 0;
    while k < S::WIDTH && k < count {
        tree[at + k] = lane(v, k);
        k += 1;
    }
}

/// `tree[at + 2 k]` in lane `k`, zero from lane `count` on.
#[inline(always)]
fn gather<S: Lane>(tree: &Tree, at: usize, count: usize) -> Value<S> {
    let mut x = [[0; 3]; 8];
    let mut k = 0;
    while k < S::WIDTH && k < count {
        x[k] = tree[at + 2 * k];
        k += 1;
    }
    load(&x)
}

/// Fills level 0 with the `count` leaves from index `first` on.
#[inline(always)]
pub fn leaf_level<S: Lane>(
    p: &[u64; 3],
    seed: &[u64; 4],
    first: u32,
    count: usize,
    tree: &mut Tree,
) {
    let mut j = 0;
    while j < count {
        let v = leaves::<S>(p, seed, first + j as u32);
        scatter(&v, tree, j, count - j);
        j += S::WIDTH;
    }
}

/// Fills level `z` from the one below.
#[inline(always)]
fn level<S: Lane>(p: &[u64; 3], first: u32, height: u32, z: u32, tree: &mut Tree) {
    let below = level_start(z - 1);
    let at = level_start(z);
    let count = 1 << (height - z);
    let mut j = 0;
    while j < count {
        let left = gather::<S>(tree, below + 2 * j, count - j);
        let right = gather::<S>(tree, below + 2 * j + 1, count - j);
        let index = consecutive::<S>((first >> z) + j as u32);
        let v = nodes(&splat(p), z, index, &left, &right);
        scatter(&v, tree, at + j, count - j);
        j += S::WIDTH;
    }
}

/// Fills `tree` with the levels 0 to `height <= 10` above the `2^height` leaves from index `first` on, a
/// multiple of `2^height`.
#[inline(always)]
pub fn subtree<S: Lane>(p: &Hash, seed: &Seed, first: u32, height: u32, tree: &mut Tree) {
    let p = words_of(p);
    leaf_level::<S>(&p, &seed_words(seed), first, 1 << height, tree);
    let mut z = 1;
    while z <= height {
        level::<S>(&p, first, height, z, tree);
        z += 1;
    }
}

/// In each byte, the sum of the four digits there, at most 12.
#[inline(always)]
fn digit_sums(x: u64) -> u64 {
    let pairs = (x & 0x3333_3333_3333_3333) + ((x >> 2) & 0x3333_3333_3333_3333);
    (pairs & 0x0f0f_0f0f_0f0f_0f0f) + ((pairs >> 4) & 0x0f0f_0f0f_0f0f_0f0f)
}

/// The sum of the 80 digits of a digest, at most 240.
#[inline(always)]
fn digit_sum(w: &[u64; 3]) -> u64 {
    let bytes = digit_sums(w[0]) + digit_sums(w[1]) + digit_sums(w[2]);
    bytes.wrapping_mul(0x0101_0101_0101_0101) >> 56
}

/// A randomizer as a number: its first 4 bytes, the next 8 and the last 8, big-endian.
#[derive(Clone, Copy)]
pub struct Counter {
    high: u32,
    middle: u64,
    low: u64,
}

impl Counter {
    pub fn new(r: &Hash) -> Counter {
        Counter {
            high: u32::from_be_bytes([r[0], r[1], r[2], r[3]]),
            middle: u64::from_be_bytes([r[4], r[5], r[6], r[7], r[8], r[9], r[10], r[11]]),
            low: u64::from_be_bytes([r[12], r[13], r[14], r[15], r[16], r[17], r[18], r[19]]),
        }
    }

    /// The words of the randomizer `self + c`, modulo `2^160`.
    #[inline(always)]
    pub fn plus(self, c: u64) -> [u64; 3] {
        let low = self.low.wrapping_add(c);
        let carry = low < c;
        let middle = self.middle.wrapping_add(carry as u64);
        let carry = carry && middle == 0;
        let high = self.high.wrapping_add(carry as u32);
        // Bytes 0 to 4 are `high`, 4 to 12 `middle` and 12 to 20 `low`.
        let m = u64::from_be_bytes(middle.to_le_bytes());
        let l = u64::from_be_bytes(low.to_le_bytes());
        [(swap(high)) | (m << 32), (m >> 32) | (l << 32), l >> 32]
    }
}

/// The randomizers from `r + c` on, one for each lane.
#[inline(always)]
fn randomizers<S: Lane>(r: Counter, c: u64) -> Value<S> {
    let mut x = [[0; 3]; 8];
    let mut k = 0;
    while k < S::WIDTH {
        x[k] = r.plus(c + k as u64);
        k += 1;
    }
    load(&x)
}

/// The digests, under the randomizers `r`, of the messages whose blocks are `block`.
#[inline(always)]
fn digest<S: Lane>(block: &[S; 17], r: &Value<S>) -> Value<S> {
    let mut a = [S::splat(0); 25];
    a[0] = r[0];
    a[1] = r[1];
    a[2] = S::xor(r[2], block[2]);
    a[3] = block[3];
    a[4] = block[4];
    a[5] = block[5];
    a[6] = block[6];
    a[7] = block[7];
    a[8] = block[8];
    a[9] = block[9];
    a[10] = block[10];
    a[11] = block[11];
    a[12] = block[12];
    a[13] = block[13];
    a[14] = block[14];
    a[15] = block[15];
    a[16] = block[16];
    hash(&a)
}

/// `block` in every lane.
#[inline(always)]
fn splat_block<S: Lane>(block: &[u64; 17]) -> [S; 17] {
    let mut out = [S::splat(0); 17];
    let mut i = 0;
    while i < 17 {
        out[i] = S::splat(block[i]);
        i += 1;
    }
    out
}

/// The first lane whose digest is a codeword, `S::WIDTH` if there is none.
#[inline(always)]
fn first_codeword<S: Lane>(d: &Value<S>) -> usize {
    let mut k = 0;
    while k < S::WIDTH && digit_sum(&lane(d, k)) != 160 {
        k += 1;
    }
    k
}

/// The least `c` in `from..to`, `to <= 2^33`, for which the digits of the digest under the randomizer
/// `r + c` sum to 160. `to` if there is none.
#[inline(always)]
pub fn search<S: Lane>(block: &[u64; 17], r: Counter, from: u64, to: u64) -> u64 {
    let block = splat_block::<S>(block);
    let mut c = from;
    let mut found = false;
    while !found && c < to {
        let k = first_codeword(&digest(&block, &randomizers(r, c)));
        found = k < S::WIDTH;
        c += k as u64;
    }
    if c < to { c } else { to }
}

/// The padded block of the message digest, with zeros for the randomizer.
pub fn digest_block(p: &Hash, root: &Hash, m: &Message, e: u32) -> [u64; 17] {
    let p = words_of(p);
    let root = words_of(root);
    [
        0,
        0,
        p[0] << 32,
        (p[0] >> 32) | (p[1] << 32),
        (p[1] >> 32) | (p[2] << 32),
        root[0],
        root[1],
        root[2] | ((word_at(&FRAME, 0)) << 32),
        word_at(&FRAME, 4),
        word_at(&FRAME, 12),
        word_at(m, 0),
        word_at(m, 8),
        word_at(m, 16),
        word_at(m, 24),
        word_at(m, 32),
        (swap(e)) | (0x01 << 32),
        LAST,
    ]
}

/// The digits of a digest.
#[inline(always)]
pub fn digits_of(w: &[u64; 3]) -> Digits {
    let d = hash_of(w);
    let mut x = [0; V];
    let mut i = 0;
    while i < V {
        x[i] = (d[i / 4] >> (6 - 2 * (i % 4) as u32)) & 3;
        i += 1;
    }
    x
}

/// The most keys whose chains advance together, one for each lane.
pub const KEYS: usize = 8;

/// A one-time key: the public parameter and the leaf index.
#[derive(Clone, Copy)]
pub struct Key {
    pub p: [u64; 3],
    pub e: u32,
}

/// The chains of up to [`KEYS`] keys, those of key `k` from `80 k` on: the value of each, its position
/// and the position it must reach.
pub struct Chains {
    pub values: [[u64; 3]; KEYS * V],
    pub from: [u8; KEYS * V],
    pub to: [u8; KEYS * V],
}

/// Up to eight chains that take the same step together.
#[derive(Clone, Copy)]
struct Group {
    chains: [usize; 8],
    count: usize,
    /// Where to look for the next group.
    next: usize,
}

/// The first `S::WIDTH` chains in `start..end` that take step `j`.
#[inline(always)]
fn group<S: Lane>(c: &Chains, j: u8, start: usize, end: usize) -> Group {
    let mut g = Group {
        chains: [0; 8],
        count: 0,
        next: start,
    };
    while g.next < end && g.count < S::WIDTH {
        let i = g.next;
        if c.from[i] <= j && j < c.to[i] {
            g.chains[g.count] = i;
            g.count += 1;
        }
        g.next = i + 1;
    }
    g
}

/// The inputs of a step, one chain in each lane.
#[derive(Clone, Copy)]
struct Step<S> {
    p: Value<S>,
    e: S,
    chain: S,
    value: Value<S>,
}

#[inline(always)]
fn load_group<S: Lane>(keys: &[Key; KEYS], c: &Chains, g: &Group) -> Step<S> {
    let mut p = [[0; 3]; 8];
    let mut e = [0; 8];
    let mut chain = [0; 8];
    let mut value = [[0; 3]; 8];
    let mut k = 0;
    while k < S::WIDTH {
        let i = g.chains[k];
        let key = keys[i / V];
        p[k] = key.p;
        e[k] = swap(key.e);
        chain[k] = swap((i % V) as u32);
        value[k] = c.values[i];
        k += 1;
    }
    Step {
        p: load(&p),
        e: S::load(&e, 0),
        chain: S::load(&chain, 0),
        value: load(&value),
    }
}

#[inline(always)]
fn store_group<S: Lane>(c: &mut Chains, g: &Group, v: &Value<S>) {
    let mut k = 0;
    while k < g.count {
        c.values[g.chains[k]] = lane(v, k);
        k += 1;
    }
}

/// Step `j` of every chain `i < end` with `from[i] <= j < to[i]`.
#[inline(always)]
fn steps<S: Lane>(keys: &[Key; KEYS], c: &mut Chains, end: usize, j: u8) {
    let position = S::splat(swap(j as u32));
    let mut next = 0;
    while next < end {
        let g = group::<S>(c, j, next, end);
        if g.count > 0 {
            let s = load_group::<S>(keys, c, &g);
            let v = chain_step(&s.p, s.e, s.chain, position, &s.value);
            store_group(c, &g, &v);
        }
        next = g.next;
    }
}

/// Advances the chains of the first `count` keys to their last positions, at most 3.
#[inline(always)]
pub fn advance<S: Lane>(keys: &[Key; KEYS], c: &mut Chains, count: usize) {
    let mut j = 0;
    while j < 3 {
        steps::<S>(keys, c, V * count, j);
        j += 1;
    }
}

/// The chain values of key `e` at the positions `x`.
#[inline(always)]
pub fn open<S: Lane>(p: &Hash, seed: &Seed, e: u32, x: &Digits) -> [u8; VALUES_LEN] {
    let p = words_of(p);
    let starts = secrets(&p, &seed_words(seed), S::splat(swap(e)));
    let mut c = Chains {
        values: [[0; 3]; KEYS * V],
        from: [0; KEYS * V],
        to: [0; KEYS * V],
    };
    let mut i = 0;
    while i < V {
        c.values[i] = lane(&take(&starts, i), 0);
        c.to[i] = x[i];
        i += 1;
    }
    advance::<S>(&[Key { p, e }; KEYS], &mut c, 1);
    let mut out = [0; VALUES_LEN];
    let mut i = 0;
    while i < V {
        out[N * i..N * i + N].copy_from_slice(&hash_of(&c.values[i]));
        i += 1;
    }
    out
}

/// A signature to verify, in words.
#[derive(Clone, Copy)]
pub struct Claim {
    key: Key,
    root: [u64; 3],
    /// The block of the message digest, without the randomizer.
    block: [u64; 17],
    randomizer: [u64; 3],
    values: [[u64; 3]; V],
    path: [[u64; 3]; 32],
}

/// The hash values at `x[at..]`.
#[inline(always)]
fn words_from<const L: usize>(x: &[u8], at: usize) -> [[u64; 3]; L] {
    let mut out = [[0; 3]; L];
    let mut i = 0;
    while i < L {
        out[i] = words_of(&hash_at(x, at + N * i));
        i += 1;
    }
    out
}

impl Claim {
    /// `None` if a length is wrong.
    pub fn new(public: &[u8], m: &[u8], signature: &[u8]) -> Option<Claim> {
        if public.len() != PUBLIC_KEY_LEN
            || m.len() != MESSAGE_LEN
            || signature.len() != SIGNATURE_LEN
        {
            return None;
        }
        let p = hash_at(public, 0);
        let root = hash_at(public, N);
        let mut message = [0; MESSAGE_LEN];
        message.copy_from_slice(m);
        let e = u32::from_be_bytes([signature[0], signature[1], signature[2], signature[3]]);
        Some(Claim {
            key: Key { p: words_of(&p), e },
            root: words_of(&root),
            block: digest_block(&p, &root, &message, e),
            randomizer: words_of(&hash_at(signature, 4)),
            values: words_from(signature, 4 + N),
            path: words_from(signature, 4 + N + VALUES_LEN),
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

/// Word `i` of the block of each lane's claim.
#[inline(always)]
fn block_word<S: Lane>(claims: &[Claim], i: usize) -> S {
    let mut x = [0; 8];
    let mut k = 0;
    while k < S::WIDTH {
        x[k] = claim_of(claims, k).block[i];
        k += 1;
    }
    S::load(&x, 0)
}

/// The digests of the claims' messages.
#[inline(always)]
fn digests<S: Lane>(claims: &[Claim]) -> Value<S> {
    let mut block = [S::splat(0); 17];
    let mut i = 2;
    while i < 17 {
        block[i] = block_word(claims, i);
        i += 1;
    }
    let mut r = [[0; 3]; 8];
    let mut k = 0;
    while k < S::WIDTH {
        r[k] = claim_of(claims, k).randomizer;
        k += 1;
    }
    digest(&block, &load(&r))
}

/// Puts the chains of a claim, whose digest has the digits `x`, in place `k`.
#[inline(always)]
fn put_chains(c: &mut Chains, k: usize, claim: &Claim, x: &Digits) {
    let mut i = 0;
    while i < V {
        c.values[V * k + i] = claim.values[i];
        c.from[V * k + i] = x[i];
        i += 1;
    }
}

/// Value `i` of each lane's key.
#[inline(always)]
fn ends<S: Lane>(c: &Chains, count: usize, i: usize) -> Value<S> {
    let mut x = [[0; 3]; 8];
    let mut k = 0;
    while k < S::WIDTH && k < count {
        x[k] = c.values[V * k + i];
        k += 1;
    }
    load(&x)
}

/// `Th` inputs of the lanes' keys: `P` and the leaf index.
#[inline(always)]
fn load_keys<S: Lane>(claims: &[Claim]) -> (Value<S>, S) {
    let mut p = [[0; 3]; 8];
    let mut e = [0; 8];
    let mut k = 0;
    while k < S::WIDTH {
        let key = claim_of(claims, k).key;
        p[k] = key.p;
        e[k] = swap(key.e);
        k += 1;
    }
    (load(&p), S::load(&e, 0))
}

/// The leaves of the lanes' keys, from the ends of their chains.
#[inline(always)]
fn leaves_of_ends<S: Lane>(p: &Value<S>, e: S, c: &Chains, count: usize) -> Value<S> {
    let mut message = leaf_message(p, e);
    let mut i = 0;
    while i < V {
        put(&mut message, 42 + N * i, &ends(c, count, i));
        i += 1;
    }
    hash_leaf(&message)
}

/// `(a, b)` where `keep` is all ones, `(b, a)` where it is zero.
#[inline(always)]
fn order<S: Lane>(keep: S, a: &Value<S>, b: &Value<S>) -> (Value<S>, Value<S>) {
    let x = [S::xor(a[0], b[0]), S::xor(a[1], b[1]), S::xor(a[2], b[2])];
    (
        [
            S::chi(a[0], keep, x[0]),
            S::chi(a[1], keep, x[1]),
            S::chi(a[2], keep, x[2]),
        ],
        [
            S::chi(b[0], keep, x[0]),
            S::chi(b[1], keep, x[1]),
            S::chi(b[2], keep, x[2]),
        ],
    )
}

/// The nodes of level `z + 1` above `v`, the nodes of level `z` on the lanes' paths.
#[inline(always)]
fn climb_level<S: Lane>(p: &Value<S>, claims: &[Claim], z: u32, v: &Value<S>) -> Value<S> {
    let mut sibling = [[0; 3]; 8];
    let mut keep = [0; 8];
    let mut parent = [0; 8];
    let mut k = 0;
    while k < S::WIDTH {
        let claim = claim_of(claims, k);
        let index = claim.key.e >> z;
        sibling[k] = claim.path[z as usize];
        keep[k] = if index & 1 == 0 { u64::MAX } else { 0 };
        parent[k] = swap(index / 2);
        k += 1;
    }
    let (left, right) = order(S::load(&keep, 0), v, &load(&sibling));
    nodes(p, z + 1, S::load(&parent, 0), &left, &right)
}

/// The roots that the lanes' leaves lead to.
#[inline(always)]
fn climb<S: Lane>(p: &Value<S>, claims: &[Claim], leaves: &Value<S>) -> Value<S> {
    let mut v = *leaves;
    let mut z = 0;
    while z < 32 {
        v = climb_level(p, claims, z, &v);
        z += 1;
    }
    v
}

#[inline(always)]
fn same(a: &[u64; 3], b: &[u64; 3]) -> bool {
    a[0] == b[0] && a[1] == b[1] && a[2] == b[2]
}

/// The roots that the ends of the claims' chains lead to.
#[inline(always)]
fn roots<S: Lane>(claims: &[Claim], c: &Chains, count: usize) -> [[u64; 3]; 8] {
    let (p, e) = load_keys::<S>(claims);
    let v = climb(&p, claims, &leaves_of_ends(&p, e, c, count));
    let mut out = [[0; 3]; 8];
    let mut k = 0;
    while k < S::WIDTH {
        out[k] = lane(&v, k);
        k += 1;
    }
    out
}

/// Whether each of `1..=S::WIDTH` claims holds. The hashes that depend on each other are made on `T`
/// if there is one claim, which would fill only one lane of `S`.
#[inline(always)]
pub fn verify<S: Lane, T: Lane>(claims: &[Claim]) -> [bool; 8] {
    let count = claims.len();
    let digest = digests::<S>(claims);
    let mut keys = [claims[0].key; KEYS];
    let mut valid = [false; 8];
    let mut c = Chains {
        values: [[0; 3]; KEYS * V],
        from: [3; KEYS * V],
        to: [3; KEYS * V],
    };
    let mut k = 0;
    while k < count {
        let w = lane(&digest, k);
        keys[k] = claims[k].key;
        if digit_sum(&w) == 160 {
            valid[k] = true;
            put_chains(&mut c, k, &claims[k], &digits_of(&w));
        }
        k += 1;
    }
    advance::<S>(&keys, &mut c, count);
    let roots = if count == 1 {
        roots::<T>(claims, &c, count)
    } else {
        roots::<S>(claims, &c, count)
    };
    let mut k = 0;
    while k < count {
        valid[k] = valid[k] && same(&roots[k], &claims[k].root);
        k += 1;
    }
    valid
}
