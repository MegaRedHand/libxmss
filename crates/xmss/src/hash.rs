//! The parameters, the addresses and the tweakable hash.

use crate::sponge::Sponge;

/// The bytes of a hash value, of the public parameter and of the randomizer.
pub const N: usize = 20;
/// The bytes of a message.
pub const MESSAGE_LEN: usize = 40;

pub type Hash = [u8; N];
pub type Seed = [u8; 32];
pub type Message = [u8; MESSAGE_LEN];

pub const CHAIN: u8 = 0;
pub const WOTS_PK: u8 = 1;
pub const TREE: u8 = 2;
pub const WOTS_PRF: u8 = 5;
pub const SURROGATE: u8 = 8;
pub const KEYS: u8 = 9;

/// FIPS 205's framing of the 18-byte context `leanXMSS:160-v1`, padded with zeros.
pub const FRAME: [u8; 20] = [
    0x00, 0x12, 0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0x3a, 0x31, 0x36, 0x30, 0x2d, 0x76,
    0x31, 0x00, 0x00, 0x00,
];

/// FIPS 205's compressed address at layer 0 and tree 0.
pub fn address(kind: u8, keypair: u32, word2: u32, word3: u32) -> [u8; 22] {
    let k = keypair.to_be_bytes();
    let a = word2.to_be_bytes();
    let b = word3.to_be_bytes();
    [
        0, 0, 0, 0, 0, 0, 0, 0, 0, kind, k[0], k[1], k[2], k[3], a[0], a[1], a[2], a[3], b[0],
        b[1], b[2], b[3],
    ]
}

/// The tweakable hash `Th(P, address, x)`.
pub fn th(p: &Hash, address: &[u8; 22], x: &[u8]) -> Hash {
    Sponge::new()
        .absorb(p)
        .absorb(address)
        .absorb(x)
        .keccak256()
}

/// `th` of the concatenation of `x` and `y`.
pub fn th2(p: &Hash, address: &[u8; 22], x: &Hash, y: &Hash) -> Hash {
    Sponge::new()
        .absorb(p)
        .absorb(address)
        .absorb(x)
        .absorb(y)
        .keccak256()
}

/// `L` secret bytes, bound to `address`.
pub fn secrets<const L: usize>(p: &Hash, address: &[u8; 22], seed: &Seed) -> [u8; L] {
    Sponge::new()
        .absorb(p)
        .absorb(address)
        .absorb(seed)
        .shake256()
}

/// The hash value at `x[at..at + N]`.
pub fn hash_at(x: &[u8], at: usize) -> Hash {
    let mut out = [0; N];
    out.copy_from_slice(&x[at..at + N]);
    out
}
