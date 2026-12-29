//! AArch64 with the SHA3 instructions: two states in the vector registers.

use core::arch::aarch64::*;

use super::Lane;
use crate::hash::{Hash, Seed};
use crate::lanes::{self, Claim, Counter, Tree};
use crate::vrf_lanes::{self, Value};
use crate::wots::{Digits, VALUES_LEN};

impl Lane for uint64x2_t {
    const WIDTH: usize = 2;
    const HOLDS_A_STATE: bool = true;

    #[inline(always)]
    fn splat(x: u64) -> Self {
        unsafe { vdupq_n_u64(x) }
    }

    #[inline(always)]
    fn load(x: &[u64], at: usize) -> Self {
        unsafe { vcombine_u64(vcreate_u64(x[at]), vcreate_u64(x[at + 1])) }
    }

    #[inline(always)]
    fn get(self, k: usize) -> u64 {
        if k == 0 {
            unsafe { vgetq_lane_u64::<0>(self) }
        } else {
            unsafe { vgetq_lane_u64::<1>(self) }
        }
    }

    #[inline(always)]
    fn shl(a: Self, n: u32) -> Self {
        unsafe { vshlq_u64(a, vdupq_n_s64(n as i64)) }
    }

    #[inline(always)]
    fn shr(a: Self, n: u32) -> Self {
        unsafe { vshlq_u64(a, vdupq_n_s64(-(n as i64))) }
    }

    #[inline(always)]
    fn xor(a: Self, b: Self) -> Self {
        unsafe { veorq_u64(a, b) }
    }

    #[inline(always)]
    fn xor3(a: Self, b: Self, c: Self) -> Self {
        unsafe { veor3q_u64(a, b, c) }
    }

    #[inline(always)]
    fn xor_rotated(a: Self, b: Self) -> Self {
        unsafe { vrax1q_u64(a, b) }
    }

    #[inline(always)]
    fn xor_rotate<const L: i32, const R: i32>(a: Self, b: Self) -> Self {
        unsafe { vxarq_u64::<R>(a, b) }
    }

    #[inline(always)]
    fn chi(a: Self, b: Self, c: Self) -> Self {
        unsafe { vbcaxq_u64(a, c, b) }
    }
}

entry_points!(uint64x2_t, uint64x2_t, "sha3");
