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
        pub(crate) fn vrf_roots(seed: &Seed, first: u64) -> [Value; 8] {
            vrf_lanes::roots::<$lane>(seed, first)
        }

        #[target_feature(enable = $feature)]
        pub(crate) fn vrf_leaves(
            seed: &Seed,
            batch: u64,
            skip: usize,
            count: usize,
            wanted: usize,
        ) -> (Value, Vec<Value>) {
            vrf_lanes::leaf_run::<$lane, $single>(seed, batch, skip, count, wanted)
        }

        #[target_feature(enable = $feature)]
        pub(crate) fn vrf_pairs(below: &[Value]) -> Vec<Value> {
            vrf_lanes::pairs::<$lane>(below)
        }

        #[target_feature(enable = $feature)]
        pub(crate) fn vrf_verify(claims: &[vrf_lanes::Claim]) -> [bool; 8] {
            if claims.len() == 1 {
                vrf_lanes::verify::<$single>(claims)
            } else {
                vrf_lanes::verify::<$lane>(claims)
            }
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

/// The parities of the columns of `a`.
#[inline(always)]
fn parities<S: Lane>(a: &[S; 25]) -> [S; 5] {
    [
        S::xor3(S::xor3(a[0], a[5], a[10]), a[15], a[20]),
        S::xor3(S::xor3(a[1], a[6], a[11]), a[16], a[21]),
        S::xor3(S::xor3(a[2], a[7], a[12]), a[17], a[22]),
        S::xor3(S::xor3(a[3], a[8], a[13]), a[18], a[23]),
        S::xor3(S::xor3(a[4], a[9], a[14]), a[19], a[24]),
    ]
}

/// One round, as [`crate::keccak::round`], from `a` into `out`. `c` holds the parities of the columns of `a`,
/// and the result those of `out`.
///
/// Each row is written before the next one is read, and the rounds go back and forth between two states in
/// memory: that keeps few enough values in use for a CPU with 16 registers.
#[inline(always)]
fn round<S: Lane>(a: &[S; 25], c: &[S; 5], rc: u64, out: &mut [S; 25]) -> [S; 5] {
    let d0 = S::xor_rotated(c[4], c[1]);
    let d1 = S::xor_rotated(c[0], c[2]);
    let d2 = S::xor_rotated(c[1], c[3]);
    let d3 = S::xor_rotated(c[2], c[4]);
    let d4 = S::xor_rotated(c[3], c[0]);
    let b0 = S::xor(a[0], d0);
    let b1 = S::xor_rotate::<44, 20>(a[6], d1);
    let b2 = S::xor_rotate::<43, 21>(a[12], d2);
    let b3 = S::xor_rotate::<21, 43>(a[18], d3);
    let b4 = S::xor_rotate::<14, 50>(a[24], d4);
    let e0 = S::xor(S::chi(b0, b1, b2), S::splat(rc));
    let e1 = S::chi(b1, b2, b3);
    let e2 = S::chi(b2, b3, b4);
    let e3 = S::chi(b3, b4, b0);
    let e4 = S::chi(b4, b0, b1);
    out[0] = e0;
    out[1] = e1;
    out[2] = e2;
    out[3] = e3;
    out[4] = e4;
    let c0 = e0;
    let c1 = e1;
    let c2 = e2;
    let c3 = e3;
    let c4 = e4;
    let b0 = S::xor_rotate::<28, 36>(a[3], d3);
    let b1 = S::xor_rotate::<20, 44>(a[9], d4);
    let b2 = S::xor_rotate::<3, 61>(a[10], d0);
    let b3 = S::xor_rotate::<45, 19>(a[16], d1);
    let b4 = S::xor_rotate::<61, 3>(a[22], d2);
    let e0 = S::chi(b0, b1, b2);
    let e1 = S::chi(b1, b2, b3);
    let e2 = S::chi(b2, b3, b4);
    let e3 = S::chi(b3, b4, b0);
    let e4 = S::chi(b4, b0, b1);
    out[5] = e0;
    out[6] = e1;
    out[7] = e2;
    out[8] = e3;
    out[9] = e4;
    let c0 = S::xor(c0, e0);
    let c1 = S::xor(c1, e1);
    let c2 = S::xor(c2, e2);
    let c3 = S::xor(c3, e3);
    let c4 = S::xor(c4, e4);
    let b0 = S::xor_rotate::<1, 63>(a[1], d1);
    let b1 = S::xor_rotate::<6, 58>(a[7], d2);
    let b2 = S::xor_rotate::<25, 39>(a[13], d3);
    let b3 = S::xor_rotate::<8, 56>(a[19], d4);
    let b4 = S::xor_rotate::<18, 46>(a[20], d0);
    let e0 = S::chi(b0, b1, b2);
    let e1 = S::chi(b1, b2, b3);
    let e2 = S::chi(b2, b3, b4);
    let e3 = S::chi(b3, b4, b0);
    let e4 = S::chi(b4, b0, b1);
    out[10] = e0;
    out[11] = e1;
    out[12] = e2;
    out[13] = e3;
    out[14] = e4;
    let c0 = S::xor(c0, e0);
    let c1 = S::xor(c1, e1);
    let c2 = S::xor(c2, e2);
    let c3 = S::xor(c3, e3);
    let c4 = S::xor(c4, e4);
    let b0 = S::xor_rotate::<27, 37>(a[4], d4);
    let b1 = S::xor_rotate::<36, 28>(a[5], d0);
    let b2 = S::xor_rotate::<10, 54>(a[11], d1);
    let b3 = S::xor_rotate::<15, 49>(a[17], d2);
    let b4 = S::xor_rotate::<56, 8>(a[23], d3);
    let e0 = S::chi(b0, b1, b2);
    let e1 = S::chi(b1, b2, b3);
    let e2 = S::chi(b2, b3, b4);
    let e3 = S::chi(b3, b4, b0);
    let e4 = S::chi(b4, b0, b1);
    out[15] = e0;
    out[16] = e1;
    out[17] = e2;
    out[18] = e3;
    out[19] = e4;
    let c0 = S::xor(c0, e0);
    let c1 = S::xor(c1, e1);
    let c2 = S::xor(c2, e2);
    let c3 = S::xor(c3, e3);
    let c4 = S::xor(c4, e4);
    let b0 = S::xor_rotate::<62, 2>(a[2], d2);
    let b1 = S::xor_rotate::<55, 9>(a[8], d3);
    let b2 = S::xor_rotate::<39, 25>(a[14], d4);
    let b3 = S::xor_rotate::<41, 23>(a[15], d0);
    let b4 = S::xor_rotate::<2, 62>(a[21], d1);
    let e0 = S::chi(b0, b1, b2);
    let e1 = S::chi(b1, b2, b3);
    let e2 = S::chi(b2, b3, b4);
    let e3 = S::chi(b3, b4, b0);
    let e4 = S::chi(b4, b0, b1);
    out[20] = e0;
    out[21] = e1;
    out[22] = e2;
    out[23] = e3;
    out[24] = e4;
    let c0 = S::xor(c0, e0);
    let c1 = S::xor(c1, e1);
    let c2 = S::xor(c2, e2);
    let c3 = S::xor(c3, e3);
    let c4 = S::xor(c4, e4);
    [c0, c1, c2, c3, c4]
}

/// The first `count` rounds, an even number, and the parities of the columns of their result.
#[inline(always)]
fn rounds<S: Lane>(state: &[S; 25], count: usize) -> ([S; 25], [S; 5]) {
    let mut a = *state;
    let mut b = *state;
    let mut c = parities(&a);
    let mut i = 0;
    while i < count {
        c = round(&a, &c, RC[i], &mut b);
        c = round(&b, &c, RC[i + 1], &mut a);
        i += 2;
    }
    (a, c)
}

/// The permutation, on every state.
#[inline(always)]
pub fn permute<S: Lane>(state: &[S; 25]) -> [S; 25] {
    let (a, _) = rounds(state, 24);
    a
}

/// The first row of the permutation. The last round computes nothing else.
#[inline(always)]
pub fn permute_first<S: Lane>(state: &[S; 25]) -> [S; 5] {
    let (b, c) = rounds(state, 22);
    let mut a = b;
    let c = round(&b, &c, RC[22], &mut a);
    let d0 = S::xor_rotated(c[4], c[1]);
    let d1 = S::xor_rotated(c[0], c[2]);
    let d2 = S::xor_rotated(c[1], c[3]);
    let d3 = S::xor_rotated(c[2], c[4]);
    let d4 = S::xor_rotated(c[3], c[0]);
    let b0 = S::xor(a[0], d0);
    let b1 = S::xor_rotate::<44, 20>(a[6], d1);
    let b2 = S::xor_rotate::<43, 21>(a[12], d2);
    let b3 = S::xor_rotate::<21, 43>(a[18], d3);
    let b4 = S::xor_rotate::<14, 50>(a[24], d4);
    [
        S::xor(S::chi(b0, b1, b2), S::splat(RC[23])),
        S::chi(b1, b2, b3),
        S::chi(b2, b3, b4),
        S::chi(b3, b4, b0),
        S::chi(b4, b0, b1),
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
