//! Keccak-f[1600] on several states at once, one kernel for each CPU.
//!
//! [`permute`] is written once, over [`Lane`]. A kernel is a `Lane` for its CPU's registers.
#![allow(unsafe_code)]

use crate::keccak::RC;

/// The engine's functions compiled for one kernel. Calling them is sound only on a CPU that has it.
#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
macro_rules! entry_points {
    ($lane:ty, $single:ty, $feature:literal) => {
        #[target_feature(enable = $feature)]
        pub(crate) fn subtree(p: &Hash, seed: &Seed, first: u32, height: u32, tree: &mut Tree) {
            lanes::subtree::<$lane>(p, seed, first, height, tree)
        }

        #[target_feature(enable = $feature)]
        pub(crate) fn search(block: &[u64; 17], r: Counter, from: u64, to: u64) -> u64 {
            lanes::search::<$lane>(block, r, from, to)
        }

        #[target_feature(enable = $feature)]
        pub(crate) fn open(p: &Hash, seed: &Seed, e: u32, x: &Digits) -> [u8; VALUES_LEN] {
            lanes::open::<$lane>(p, seed, e, x)
        }

        #[target_feature(enable = $feature)]
        pub(crate) fn verify(claims: &[Claim]) -> [bool; 8] {
            lanes::verify::<$lane, $single>(claims)
        }
    };
}

#[cfg(target_arch = "x86_64")]
pub mod avx2;
#[cfg(target_arch = "x86_64")]
pub mod avx512;
#[cfg(target_arch = "aarch64")]
pub mod neon;

/// The same lane of several states. Each operation works on every state separately.
pub trait Lane: Copy {
    /// The number of states.
    const WIDTH: usize;
    /// `x` in every state.
    fn splat(x: u64) -> Self;
    /// `x[at + k]` in state `k`.
    fn load(x: &[u64], at: usize) -> Self;
    /// The lane of state `k`.
    fn get(self, k: usize) -> u64;
    /// `a << n`, `n < 64`
    fn shl(a: Self, n: u32) -> Self;
    /// `a >> n`, `n < 64`
    fn shr(a: Self, n: u32) -> Self;
    /// `a ^ b`
    fn xor(a: Self, b: Self) -> Self;
    /// `a ^ b ^ c`
    fn xor3(a: Self, b: Self, c: Self) -> Self;
    /// `a ^ b.rotate_left(1)`
    fn xor_rotated(a: Self, b: Self) -> Self;
    /// `(a ^ b).rotate_left(L)`, with `R = 64 - L`
    fn xor_rotate<const L: i32, const R: i32>(a: Self, b: Self) -> Self;
    /// `a ^ (!b & c)`
    fn chi(a: Self, b: Self, c: Self) -> Self;
}

/// One round, as [`crate::keccak::round`].
#[inline(always)]
pub fn round<S: Lane>(a: &[S; 25], rc: u64) -> [S; 25] {
    let c0 = S::xor3(S::xor3(a[0], a[5], a[10]), a[15], a[20]);
    let c1 = S::xor3(S::xor3(a[1], a[6], a[11]), a[16], a[21]);
    let c2 = S::xor3(S::xor3(a[2], a[7], a[12]), a[17], a[22]);
    let c3 = S::xor3(S::xor3(a[3], a[8], a[13]), a[18], a[23]);
    let c4 = S::xor3(S::xor3(a[4], a[9], a[14]), a[19], a[24]);
    let d0 = S::xor_rotated(c4, c1);
    let d1 = S::xor_rotated(c0, c2);
    let d2 = S::xor_rotated(c1, c3);
    let d3 = S::xor_rotated(c2, c4);
    let d4 = S::xor_rotated(c3, c0);
    let b0 = S::xor(a[0], d0);
    let b1 = S::xor_rotate::<44, 20>(a[6], d1);
    let b2 = S::xor_rotate::<43, 21>(a[12], d2);
    let b3 = S::xor_rotate::<21, 43>(a[18], d3);
    let b4 = S::xor_rotate::<14, 50>(a[24], d4);
    let b5 = S::xor_rotate::<28, 36>(a[3], d3);
    let b6 = S::xor_rotate::<20, 44>(a[9], d4);
    let b7 = S::xor_rotate::<3, 61>(a[10], d0);
    let b8 = S::xor_rotate::<45, 19>(a[16], d1);
    let b9 = S::xor_rotate::<61, 3>(a[22], d2);
    let b10 = S::xor_rotate::<1, 63>(a[1], d1);
    let b11 = S::xor_rotate::<6, 58>(a[7], d2);
    let b12 = S::xor_rotate::<25, 39>(a[13], d3);
    let b13 = S::xor_rotate::<8, 56>(a[19], d4);
    let b14 = S::xor_rotate::<18, 46>(a[20], d0);
    let b15 = S::xor_rotate::<27, 37>(a[4], d4);
    let b16 = S::xor_rotate::<36, 28>(a[5], d0);
    let b17 = S::xor_rotate::<10, 54>(a[11], d1);
    let b18 = S::xor_rotate::<15, 49>(a[17], d2);
    let b19 = S::xor_rotate::<56, 8>(a[23], d3);
    let b20 = S::xor_rotate::<62, 2>(a[2], d2);
    let b21 = S::xor_rotate::<55, 9>(a[8], d3);
    let b22 = S::xor_rotate::<39, 25>(a[14], d4);
    let b23 = S::xor_rotate::<41, 23>(a[15], d0);
    let b24 = S::xor_rotate::<2, 62>(a[21], d1);
    [
        S::xor(S::chi(b0, b1, b2), S::splat(rc)),
        S::chi(b1, b2, b3),
        S::chi(b2, b3, b4),
        S::chi(b3, b4, b0),
        S::chi(b4, b0, b1),
        S::chi(b5, b6, b7),
        S::chi(b6, b7, b8),
        S::chi(b7, b8, b9),
        S::chi(b8, b9, b5),
        S::chi(b9, b5, b6),
        S::chi(b10, b11, b12),
        S::chi(b11, b12, b13),
        S::chi(b12, b13, b14),
        S::chi(b13, b14, b10),
        S::chi(b14, b10, b11),
        S::chi(b15, b16, b17),
        S::chi(b16, b17, b18),
        S::chi(b17, b18, b19),
        S::chi(b18, b19, b15),
        S::chi(b19, b15, b16),
        S::chi(b20, b21, b22),
        S::chi(b21, b22, b23),
        S::chi(b22, b23, b24),
        S::chi(b23, b24, b20),
        S::chi(b24, b20, b21),
    ]
}

/// The permutation, on every state.
#[inline(always)]
pub fn permute<S: Lane>(state: &[S; 25]) -> [S; 25] {
    let mut a = *state;
    let mut i = 0;
    while i < 24 {
        a = round(&a, RC[i]);
        i += 1;
    }
    a
}

/// The first three lanes of the permutation. The last round computes nothing else.
#[inline(always)]
pub fn permute_first<S: Lane>(state: &[S; 25]) -> [S; 3] {
    let mut a = *state;
    let mut i = 0;
    while i < 23 {
        a = round(&a, RC[i]);
        i += 1;
    }
    let c0 = S::xor3(S::xor3(a[0], a[5], a[10]), a[15], a[20]);
    let c1 = S::xor3(S::xor3(a[1], a[6], a[11]), a[16], a[21]);
    let c2 = S::xor3(S::xor3(a[2], a[7], a[12]), a[17], a[22]);
    let c3 = S::xor3(S::xor3(a[3], a[8], a[13]), a[18], a[23]);
    let c4 = S::xor3(S::xor3(a[4], a[9], a[14]), a[19], a[24]);
    let b0 = S::xor(a[0], S::xor_rotated(c4, c1));
    let b1 = S::xor_rotate::<44, 20>(a[6], S::xor_rotated(c0, c2));
    let b2 = S::xor_rotate::<43, 21>(a[12], S::xor_rotated(c1, c3));
    let b3 = S::xor_rotate::<21, 43>(a[18], S::xor_rotated(c2, c4));
    let b4 = S::xor_rotate::<14, 50>(a[24], S::xor_rotated(c3, c0));
    [
        S::xor(S::chi(b0, b1, b2), S::splat(RC[23])),
        S::chi(b1, b2, b3),
        S::chi(b2, b3, b4),
    ]
}

impl Lane for u64 {
    const WIDTH: usize = 1;

    #[inline(always)]
    fn splat(x: u64) -> u64 {
        x
    }

    #[inline(always)]
    fn load(x: &[u64], at: usize) -> u64 {
        x[at]
    }

    #[inline(always)]
    fn get(self, _k: usize) -> u64 {
        self
    }

    #[inline(always)]
    fn shl(a: u64, n: u32) -> u64 {
        a << n
    }

    #[inline(always)]
    fn shr(a: u64, n: u32) -> u64 {
        a >> n
    }

    #[inline(always)]
    fn xor(a: u64, b: u64) -> u64 {
        a ^ b
    }

    #[inline(always)]
    fn xor3(a: u64, b: u64, c: u64) -> u64 {
        a ^ b ^ c
    }

    #[inline(always)]
    fn xor_rotated(a: u64, b: u64) -> u64 {
        a ^ b.rotate_left(1)
    }

    #[inline(always)]
    fn xor_rotate<const L: i32, const R: i32>(a: u64, b: u64) -> u64 {
        (a ^ b).rotate_left(L as u32)
    }

    #[inline(always)]
    fn chi(a: u64, b: u64, c: u64) -> u64 {
        a ^ (!b & c)
    }
}
