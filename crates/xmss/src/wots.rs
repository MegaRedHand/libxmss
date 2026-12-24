//! WOTS+C, the one-time signature at leaf index `e`.

use crate::hash::{
    CHAIN, FRAME, Hash, Message, N, Seed, WOTS_PK, WOTS_PRF, address, hash_at, secrets, th,
};
use crate::sponge::Sponge;

/// The chains, one for each digit.
pub const V: usize = 80;
/// The positions of a chain.
pub const W: u8 = 4;
/// The sum of the digits of a codeword.
pub const TARGET_SUM: u32 = 160;
/// The bytes of the `V` chain values.
pub const VALUES_LEN: usize = V * N;
/// The signer's search stops after this many attempts.
pub const ATTEMPTS: u64 = 1 << 32;

pub type Digits = [u8; V];

/// The value of chain `i` at position `stop`, from its value at position `start`.
pub fn chain(p: &Hash, e: u32, i: usize, value: Hash, start: u8, stop: u8) -> Hash {
    let mut value = value;
    let mut j = start;
    while j < stop {
        value = th(p, &address(CHAIN, e, i as u32, j as u32), &value);
        j += 1;
    }
    value
}

/// The digits of the digest of the message under the randomizer `r`, most significant first.
pub fn digits(p: &Hash, root: &Hash, e: u32, m: &Message, r: &Hash) -> Digits {
    let d: Hash = Sponge::new()
        .absorb(r)
        .absorb(p)
        .absorb(root)
        .absorb(&FRAME)
        .absorb(m)
        .absorb(&e.to_be_bytes())
        .keccak256();
    let mut x = [0; V];
    let mut i = 0;
    while i < V {
        x[i] = (d[i / 4] >> (6 - 2 * (i % 4) as u32)) & 3;
        i += 1;
    }
    x
}

/// Whether the digits sum to `TARGET_SUM`.
pub fn is_codeword(x: &Digits) -> bool {
    let mut sum: u32 = 0;
    let mut i = 0;
    while i < V {
        sum += x[i] as u32;
        i += 1;
    }
    sum == TARGET_SUM
}

/// The starts of the chains.
pub fn wots_secrets(p: &Hash, seed: &Seed, e: u32) -> [u8; VALUES_LEN] {
    secrets(p, &address(WOTS_PRF, e, 0, 0), seed)
}

/// The leaf at index `e`.
pub fn leaf(p: &Hash, seed: &Seed, e: u32) -> Hash {
    let mut values = wots_secrets(p, seed, e);
    let mut i = 0;
    while i < V {
        let end = chain(p, e, i, hash_at(&values, i * N), 0, W - 1);
        values[i * N..i * N + N].copy_from_slice(&end);
        i += 1;
    }
    th(p, &address(WOTS_PK, e, 0, 0), &values)
}

/// The leaf that the chain values of a signature lead to, `None` if the digits are not a codeword.
pub fn leaf_from_values(
    p: &Hash,
    root: &Hash,
    e: u32,
    m: &Message,
    r: &Hash,
    values: &[u8; VALUES_LEN],
) -> Option<Hash> {
    let x = digits(p, root, e, m, r);
    if !is_codeword(&x) {
        return None;
    }
    let mut ends = [0; VALUES_LEN];
    let mut i = 0;
    while i < V {
        let end = chain(p, e, i, hash_at(values, i * N), x[i], W - 1);
        ends[i * N..i * N + N].copy_from_slice(&end);
        i += 1;
    }
    Some(th(p, &address(WOTS_PK, e, 0, 0), &ends))
}

/// The chain values at the positions `x`.
pub fn open(p: &Hash, seed: &Seed, e: u32, x: &Digits) -> [u8; VALUES_LEN] {
    let mut values = wots_secrets(p, seed, e);
    let mut i = 0;
    while i < V {
        let value = chain(p, e, i, hash_at(&values, i * N), 0, x[i]);
        values[i * N..i * N + N].copy_from_slice(&value);
        i += 1;
    }
    values
}

/// `r + 1`, big-endian, modulo `2^160`.
pub fn increment(r: Hash) -> Hash {
    let mut r = r;
    let mut i = N;
    while i > 0 {
        i -= 1;
        if r[i] < 255 {
            r[i] += 1;
            return r;
        }
        r[i] = 0;
    }
    r
}

/// The first randomizer from `first` on whose digits are a codeword, and the digits.
pub fn randomizer(
    p: &Hash,
    root: &Hash,
    e: u32,
    m: &Message,
    first: Hash,
) -> Option<(Hash, Digits)> {
    let mut r = first;
    let mut c = 0;
    while c < ATTEMPTS {
        let x = digits(p, root, e, m, &r);
        if is_codeword(&x) {
            return Some((r, x));
        }
        r = increment(r);
        c += 1;
    }
    None
}
