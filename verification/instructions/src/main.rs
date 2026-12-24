//! Runs the vector instructions of the kernels on this CPU and prints, for each run, a line
//! `<instruction> <immediate or -> <inputs> = <outputs>`, in hex words. `../lean/Instructions.lean`
//! runs the Lean models of `Code/FunsExternal.lean` on the same inputs and compares the outputs.

/// 512 runs of each instruction, or the ones that the first argument gives (`first..last`).
fn runs() -> std::ops::Range<usize> {
    let bounds = std::env::args().nth(1).unwrap_or("0..512".into());
    let (first, last) = bounds.split_once("..").expect("first..last");
    first.parse().unwrap()..last.parse().unwrap()
}

/// Edge cases first, then random words.
fn words(random: &mut u64, i: usize) -> u64 {
    const EDGES: [u64; 8] = [
        0,
        u64::MAX,
        1,
        1 << 63,
        u64::MAX >> 1,
        0xffff_ffff,
        0x0123_4567_89ab_cdef,
        0xff,
    ];
    *random ^= *random << 13;
    *random ^= *random >> 7;
    *random ^= *random << 17;
    if i < 64 {
        EDGES[(*random >> 32) as usize % 8]
    } else {
        *random
    }
}

fn print(name: &str, immediate: Option<i32>, inputs: &[u64], outputs: &[u64]) {
    let hex = |x: &[u64]| {
        x.iter()
            .map(|x| format!("{x:x}"))
            .collect::<Vec<_>>()
            .join(" ")
    };
    let immediate = immediate.map_or("-".into(), |n| n.to_string());
    println!("{name} {immediate} {} = {}", hex(inputs), hex(outputs));
}

/// Calls `$run::<n>` for each immediate that the kernels use.
macro_rules! immediates {
    ($run:ident($x:expr); $($n:literal)*) => { $($run::<$n>($x);)* };
}

#[cfg(target_arch = "aarch64")]
mod cpu {
    use super::{print, runs, words};
    use core::arch::aarch64::*;

    unsafe fn load(x: &[u64]) -> uint64x2_t {
        unsafe { vld1q_u64(x.as_ptr()) }
    }

    unsafe fn store(x: uint64x2_t) -> [u64; 2] {
        let mut out = [0; 2];
        unsafe { vst1q_u64(out.as_mut_ptr(), x) };
        out
    }

    #[target_feature(enable = "sha3")]
    unsafe fn xar<const N: i32>(x: &[u64; 6]) {
        unsafe {
            let out = store(vxarq_u64::<N>(load(x), load(&x[2..])));
            print("xar", Some(N), &x[..4], &out);
        }
    }

    #[target_feature(enable = "sha3")]
    unsafe fn all() {
        let mut random = 0x1234_5678_9abc_def1;
        for i in runs() {
            let x: [u64; 6] = std::array::from_fn(|_| words(&mut random, i));
            unsafe {
                let (a, b, c) = (load(&x), load(&x[2..]), load(&x[4..]));
                print("bcax", None, &x, &store(vbcaxq_u64(a, b, c)));
                print("eor3", None, &x, &store(veor3q_u64(a, b, c)));
                print("rax1", None, &x[..4], &store(vrax1q_u64(a, b)));
                print("eor", None, &x[..4], &store(veorq_u64(a, b)));
                print(
                    "create",
                    None,
                    &x[..1],
                    &[vget_lane_u64::<0>(vcreate_u64(x[0]))],
                );
                let both = vcombine_u64(vcreate_u64(x[0]), vcreate_u64(x[1]));
                print("combine", None, &x[..2], &store(both));
                print("dup", None, &x[..1], &store(vdupq_n_u64(x[0])));
                let signed = vdupq_n_s64(x[0] as i64);
                print("dups", None, &x[..1], &store(vreinterpretq_u64_s64(signed)));
                print("get", Some(0), &x[..2], &[vgetq_lane_u64::<0>(a)]);
                print("get", Some(1), &x[..2], &[vgetq_lane_u64::<1>(a)]);
                // The kernels shift by 0 to 63 either way. The other counts test the model's edges.
                for n in [i as i64 % 65, -(i as i64 % 65), x[2] as i64] {
                    let out = store(vshlq_u64(a, vdupq_n_s64(n)));
                    print("ushl", None, &[x[0], x[1], n as u64, n as u64], &out);
                }
                immediates!(xar(&x); 2 3 8 9 19 20 21 23 25 28 36 37 39 43 44 45 46 49 50 54 56 58
                    61 62 63);
            }
        }
    }

    pub fn run() {
        if !std::arch::is_aarch64_feature_detected!("sha3") {
            eprintln!("this CPU has no SHA3 instructions");
            std::process::exit(1);
        }
        unsafe { all() }
    }
}

#[cfg(target_arch = "x86_64")]
mod cpu {
    use super::{print, runs, words};
    use core::arch::x86_64::*;

    unsafe fn load(x: &[u64]) -> __m256i {
        unsafe { _mm256_loadu_si256(x[..4].as_ptr().cast()) }
    }

    unsafe fn store(x: __m256i) -> [u64; 4] {
        let mut out = [0; 4];
        unsafe { _mm256_storeu_si256(out.as_mut_ptr().cast(), x) };
        out
    }

    unsafe fn load512(x: &[u64]) -> __m512i {
        unsafe { _mm512_loadu_si512(x[..8].as_ptr().cast()) }
    }

    unsafe fn store512(x: __m512i) -> [u64; 8] {
        let mut out = [0; 8];
        unsafe { _mm512_storeu_si512(out.as_mut_ptr().cast(), x) };
        out
    }

    unsafe fn store128(x: __m128i) -> [u64; 2] {
        let mut out = [0; 2];
        unsafe { _mm_storeu_si128(out.as_mut_ptr().cast(), x) };
        out
    }

    /// A shift count: 0 to 65, or a random word.
    fn count(i: usize, x: u64) -> [u64; 2] {
        [
            if i.is_multiple_of(4) {
                x
            } else {
                i as u64 % 66
            },
            x,
        ]
    }

    #[target_feature(enable = "avx2")]
    unsafe fn shifts<const N: i32>(x: &[u64; 24]) {
        unsafe {
            print(
                "slli",
                Some(N),
                &x[..4],
                &store(_mm256_slli_epi64::<N>(load(x))),
            );
            print(
                "srli",
                Some(N),
                &x[..4],
                &store(_mm256_srli_epi64::<N>(load(x))),
            );
        }
    }

    #[target_feature(enable = "avx2")]
    unsafe fn avx2() {
        let mut random = 0x1234_5678_9abc_def1;
        for i in runs() {
            let x: [u64; 24] = std::array::from_fn(|_| words(&mut random, i));
            let s = x.map(|x| x as i64);
            unsafe {
                let (a, b) = (load(&x), load(&x[4..]));
                print(
                    "set",
                    None,
                    &x[..4],
                    &store(_mm256_set_epi64x(s[0], s[1], s[2], s[3])),
                );
                print("set1", None, &x[..1], &store(_mm256_set1_epi64x(s[0])));
                print("add", None, &x[..8], &store(_mm256_add_epi64(a, b)));
                print("andnot", None, &x[..8], &store(_mm256_andnot_si256(a, b)));
                print("or", None, &x[..8], &store(_mm256_or_si256(a, b)));
                print("xor", None, &x[..8], &store(_mm256_xor_si256(a, b)));
                let n = count(i, x[8]);
                let by = _mm_loadu_si128(n.as_ptr().cast());
                let inputs = [x[0], x[1], x[2], x[3], n[0], n[1]];
                print("sll", None, &inputs, &store(_mm256_sll_epi64(a, by)));
                print("srl", None, &inputs, &store(_mm256_srl_epi64(a, by)));
                print(
                    "cvt32",
                    None,
                    &x[..1],
                    &store128(_mm_cvtsi32_si128(x[0] as i32)),
                );
                print(
                    "extract",
                    Some(0),
                    &x[..4],
                    &[_mm256_extract_epi64::<0>(a) as u64],
                );
                print(
                    "extract",
                    Some(1),
                    &x[..4],
                    &[_mm256_extract_epi64::<1>(a) as u64],
                );
                print(
                    "extract",
                    Some(2),
                    &x[..4],
                    &[_mm256_extract_epi64::<2>(a) as u64],
                );
                print(
                    "extract",
                    Some(3),
                    &x[..4],
                    &[_mm256_extract_epi64::<3>(a) as u64],
                );
                immediates!(shifts(&x); 1 2 3 6 8 9 10 14 15 18 19 20 21 23 25 27 28 36 37 39 41 43
                    44 45 46 49 50 54 55 56 58 61 62 63);
            }
        }
    }

    #[target_feature(enable = "avx512f")]
    unsafe fn rotations<const N: i32>(x: &[u64; 24]) {
        unsafe {
            print(
                "rol512",
                Some(N),
                &x[..8],
                &store512(_mm512_rol_epi64::<N>(load512(x))),
            );
            print(
                "ror512",
                Some(N),
                &x[..8],
                &store512(_mm512_ror_epi64::<N>(load512(x))),
            );
        }
    }

    #[target_feature(enable = "avx512f")]
    unsafe fn ternary<const N: i32>(x: &[u64; 24]) {
        unsafe {
            let (a, b, c) = (load512(x), load512(&x[8..]), load512(&x[16..]));
            let out = store512(_mm512_ternarylogic_epi64::<N>(a, b, c));
            print("ternary512", Some(N), x, &out);
        }
    }

    #[target_feature(enable = "avx512f")]
    unsafe fn avx512() {
        let mut random = 0x1234_5678_9abc_def1;
        for i in runs() {
            let x: [u64; 24] = std::array::from_fn(|_| words(&mut random, i));
            let s = x.map(|x| x as i64);
            unsafe {
                let (a, b) = (load512(&x), load512(&x[8..]));
                let set = _mm512_set_epi64(s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]);
                print("set512", None, &x[..8], &store512(set));
                print("set1512", None, &x[..1], &store512(_mm512_set1_epi64(s[0])));
                print("xor512", None, &x[..16], &store512(_mm512_xor_si512(a, b)));
                let n = count(i, x[8]);
                let by = _mm_loadu_si128(n.as_ptr().cast());
                let mut inputs = [0; 10];
                inputs[..8].copy_from_slice(&x[..8]);
                inputs[8..].copy_from_slice(&n);
                print("sll512", None, &inputs, &store512(_mm512_sll_epi64(a, by)));
                print("srl512", None, &inputs, &store512(_mm512_srl_epi64(a, by)));
                print("low512", None, &x[..8], &store(_mm512_castsi512_si256(a)));
                print(
                    "half512",
                    Some(0),
                    &x[..8],
                    &store(_mm512_extracti64x4_epi64::<0>(a)),
                );
                print(
                    "half512",
                    Some(1),
                    &x[..8],
                    &store(_mm512_extracti64x4_epi64::<1>(a)),
                );
                immediates!(rotations(&x); 1 2 3 8 9 19 20 21 23 25 28 36 37 39 43 44 45 46 49 50 54
                    56 58 61 62 63);
                immediates!(ternary(&x); 0x96 0xd2);
            }
        }
    }

    pub fn run() {
        if is_x86_feature_detected!("avx2") {
            unsafe { avx2() }
        }
        if is_x86_feature_detected!("avx512f") {
            unsafe { avx512() }
        }
    }
}

fn main() {
    cpu::run()
}
