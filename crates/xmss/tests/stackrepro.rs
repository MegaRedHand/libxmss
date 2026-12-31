//! No operation leaves a secret on the stack, in a release build.
#![allow(unsafe_code)]
// Reading what other functions left on the stack is not defined behaviour, which Miri would report.
#![cfg(not(any(miri, debug_assertions)))]

use libxmss::hash::{KEYS, WOTS_PRF, address};
use libxmss::scheme::{self, keygen};
use libxmss::signer::{Keygen, Signer};
use libxmss::sponge::Sponge;
use libxmss::vrf;

const SEED: [u8; 32] = [
    0x9c, 0x31, 0xe7, 0x5a, 0x02, 0xb8, 0x6f, 0xd4, 0x1b, 0xa3, 0x7e, 0xc6, 0x48, 0xf1, 0x25, 0x8d,
    0x60, 0xdb, 0x13, 0x97, 0xae, 0x4c, 0xf8, 0x36, 0xc9, 0x72, 0x05, 0xbe, 0x5d, 0xe0, 0x84, 0x1f,
];
/// More than any operation uses.
const DEPTH: usize = 512 << 10;

/// Copies the `DEPTH` bytes below a variable of this function, the deepest first.
#[inline(never)]
fn copy_below(out: &mut [u8]) {
    let here = 0u8;
    let start = std::ptr::from_ref(&here).wrapping_sub(DEPTH);
    for (i, byte) in out.iter_mut().enumerate() {
        // SAFETY: the thread's stack is larger than this. Volatile, as nothing lives there.
        *byte = unsafe { start.wrapping_add(i).read_volatile() };
    }
}

type Secrets = Vec<(&'static str, Vec<u8>)>;

/// The secrets of a key over `2^b` leaves.
fn secrets(b: u32) -> Secrets {
    let last = ((1u64 << b) - 1) as u32;
    let derived: [u8; 52] = Sponge::new()
        .absorb(b"leanXMSS\0\0\0\0\0\0\0\0")
        .absorb(&last.to_be_bytes())
        .absorb(&address(KEYS, 0, 0, 0))
        .absorb(&SEED)
        .shake256();
    let chains: [u8; 1600] = Sponge::new()
        .absorb(&derived[..20])
        .absorb(&address(WOTS_PRF, last, 0, 0))
        .absorb(&SEED)
        .shake256();
    vec![
        ("seed", SEED.to_vec()),
        ("prf", derived[20..].to_vec()),
        ("chains", chains.to_vec()),
    ]
}

/// The secrets of a key of leanVRF, of the first `count` batches.
fn vrf_secrets(count: u64) -> Secrets {
    let batch = |i: u64| -> [u8; 40960] {
        Sponge::new()
            .absorb(b"VRF_SECRET")
            .absorb(&SEED)
            .absorb(&i.to_le_bytes())
            .shake256()
    };
    let batches = (0..count).flat_map(batch).collect();
    vec![("seed", SEED.to_vec()), ("slots", batches)]
}

/// Where a part of a secret is below the stack pointer after `work`, as distances from it. What is in
/// `public` too, as a signature, is no secret.
fn left_by<T>(
    secrets: &Secrets,
    public: &[u8],
    work: impl FnOnce() -> T + Send,
) -> Vec<(&'static str, usize)> {
    let mut stack = vec![0; DEPTH];
    std::thread::scope(|scope| {
        let thread = std::thread::Builder::new().stack_size(8 << 20);
        let run = || {
            let value = work();
            copy_below(&mut stack);
            drop(value);
        };
        thread.spawn_scoped(scope, run).unwrap().join().unwrap();
    });
    let mut found = Vec::new();
    let public: std::collections::HashSet<&[u8]> = public.windows(8).collect();
    for (name, secret) in secrets {
        // Eight bytes, as the lanes of a hash hold them, at any distance from each other.
        let mut parts: std::collections::HashSet<&[u8]> = secret.windows(8).collect();
        parts.retain(|x| !public.contains(x));
        let at = stack
            .windows(8)
            .enumerate()
            .filter(|(_, x)| parts.contains(x));
        found.extend(at.map(|(i, _)| (*name, DEPTH - i)));
    }
    found
}

fn check<T>(what: &str, b: u32, public: &[u8], work: impl FnOnce() -> T + Send) {
    check_for(&secrets(b), what, public, work);
}

fn check_for<T>(secrets: &Secrets, what: &str, public: &[u8], work: impl FnOnce() -> T + Send) {
    let found = left_by(secrets, public, work);
    let first = &found[..found.len().min(4)];
    assert!(
        found.is_empty(),
        "{what}: {} parts, as {first:?}",
        found.len()
    );
}


#[inline(never)]
fn leak(x: [u8; 32]) { std::hint::black_box([x; 8]); }

fn after(first: Option<[u8; 32]>) -> (usize, String) {
    let (mut bad, mut example) = (0, String::new());
    for _ in 0..40 {
        for b in [0, 3] { for threads in [1, 2] {
            let mut keygen = Keygen::new(&SEED, b, Vec::new()).unwrap();
            if let Some(x) = first { left_by(&secrets(b), &[], || leak(x)); }
            let found = left_by(&secrets(b), &[], || keygen.advance(2, threads));
            if !found.is_empty() { bad += 1; example = format!("{} parts, {:?}", found.len(), &found[..4.min(found.len())]); }
        }}
    }
    (bad, example)
}
#[test]
fn repro() {
    println!("REPRO no leak before: {:?} of 160", after(None));
    println!("REPRO another secret leaked before: {:?} of 160", after(Some([0x77; 32])));
    println!("REPRO the seed leaked before: {:?} of 160", after(Some(SEED)));
}
