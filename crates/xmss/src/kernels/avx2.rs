//! x86-64 with AVX2: four states.

use core::arch::x86_64::*;

use super::Lane;
use crate::hash::{Hash, Seed};
use crate::lanes::{self, Claim, Counter, Tree};
use crate::vrf_lanes::{self, Value};
use crate::wots::{Digits, VALUES_LEN};

impl Lane for __m256i {
    const WIDTH: usize = 4;
    const HOLDS_A_STATE: bool = false;

    #[inline(always)]
    fn splat(x: u64) -> Self {
        unsafe { _mm256_set1_epi64x(x as i64) }
    }

    #[inline(always)]
    fn load(x: &[u64], at: usize) -> Self {
        unsafe {
            _mm256_set_epi64x(
                x[at + 3] as i64,
                x[at + 2] as i64,
                x[at + 1] as i64,
                x[at] as i64,
            )
        }
    }

    #[inline(always)]
    fn get(self, k: usize) -> u64 {
        unsafe {
            (match k {
                0 => _mm256_extract_epi64::<0>(self),
                1 => _mm256_extract_epi64::<1>(self),
                2 => _mm256_extract_epi64::<2>(self),
                _ => _mm256_extract_epi64::<3>(self),
            }) as u64
        }
    }

    #[inline(always)]
    fn shl(a: Self, n: u32) -> Self {
        unsafe { _mm256_sll_epi64(a, _mm_cvtsi32_si128(n as i32)) }
    }

    #[inline(always)]
    fn shr(a: Self, n: u32) -> Self {
        unsafe { _mm256_srl_epi64(a, _mm_cvtsi32_si128(n as i32)) }
    }

    #[inline(always)]
    fn xor(a: Self, b: Self) -> Self {
        unsafe { _mm256_xor_si256(a, b) }
    }

    #[inline(always)]
    fn xor3(a: Self, b: Self, c: Self) -> Self {
        Self::xor(Self::xor(a, b), c)
    }

    #[inline(always)]
    fn xor_rotated(a: Self, b: Self) -> Self {
        unsafe { Self::xor3(a, _mm256_add_epi64(b, b), _mm256_srli_epi64::<63>(b)) }
    }

    #[inline(always)]
    fn xor_rotate<const L: i32, const R: i32>(a: Self, b: Self) -> Self {
        unsafe {
            let x = Self::xor(a, b);
            _mm256_or_si256(_mm256_slli_epi64::<L>(x), _mm256_srli_epi64::<R>(x))
        }
    }

    #[inline(always)]
    fn chi(a: Self, b: Self, c: Self) -> Self {
        unsafe { Self::xor(a, _mm256_andnot_si256(b, c)) }
    }
}

// BMI is for the single lane: `andn` and `rorx`.
entry_points!(__m256i, u64, "avx2,bmi1,bmi2");
