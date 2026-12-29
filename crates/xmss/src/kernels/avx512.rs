//! x86-64 with AVX-512: eight states.

use core::arch::x86_64::*;

use super::Lane;
use crate::hash::{Hash, Seed};
use crate::lanes::{self, Claim, Counter, Tree};
use crate::vrf_lanes::{self, Value};
use crate::wots::{Digits, VALUES_LEN};

impl Lane for __m512i {
    const WIDTH: usize = 8;
    const HOLDS_A_STATE: bool = true;

    #[inline(always)]
    fn splat(x: u64) -> Self {
        unsafe { _mm512_set1_epi64(x as i64) }
    }

    #[inline(always)]
    fn load(x: &[u64], at: usize) -> Self {
        unsafe {
            _mm512_set_epi64(
                x[at + 7] as i64,
                x[at + 6] as i64,
                x[at + 5] as i64,
                x[at + 4] as i64,
                x[at + 3] as i64,
                x[at + 2] as i64,
                x[at + 1] as i64,
                x[at] as i64,
            )
        }
    }

    #[inline(always)]
    fn get(self, k: usize) -> u64 {
        let half = if k < 4 {
            unsafe { _mm512_castsi512_si256(self) }
        } else {
            unsafe { _mm512_extracti64x4_epi64::<1>(self) }
        };
        half.get(k % 4)
    }

    #[inline(always)]
    fn shl(a: Self, n: u32) -> Self {
        unsafe { _mm512_sll_epi64(a, _mm_cvtsi32_si128(n as i32)) }
    }

    #[inline(always)]
    fn shr(a: Self, n: u32) -> Self {
        unsafe { _mm512_srl_epi64(a, _mm_cvtsi32_si128(n as i32)) }
    }

    #[inline(always)]
    fn xor(a: Self, b: Self) -> Self {
        unsafe { _mm512_xor_si512(a, b) }
    }

    #[inline(always)]
    fn xor3(a: Self, b: Self, c: Self) -> Self {
        unsafe { _mm512_ternarylogic_epi64::<0x96>(a, b, c) }
    }

    #[inline(always)]
    fn xor_rotated(a: Self, b: Self) -> Self {
        unsafe { _mm512_xor_si512(a, _mm512_rol_epi64::<1>(b)) }
    }

    #[inline(always)]
    fn xor_rotate<const L: i32, const R: i32>(a: Self, b: Self) -> Self {
        unsafe { _mm512_ror_epi64::<R>(_mm512_xor_si512(a, b)) }
    }

    #[inline(always)]
    fn chi(a: Self, b: Self, c: Self) -> Self {
        unsafe { _mm512_ternarylogic_epi64::<0xd2>(a, b, c) }
    }
}

entry_points!(__m512i, __m512i, "avx512f");
