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

/// Zeroes what `copy_below` reads. A new thread can get the stack of one that finished, with what another test
/// left there.
#[inline(never)]
fn clear_below() {
    std::hint::black_box([0u8; DEPTH]);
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
            clear_below();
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

/// The search finds a secret that is there.
#[test]
fn a_leak_is_found() {
    #[inline(never)]
    fn leak() {
        std::hint::black_box([SEED; 8]);
    }
    assert!(!left_by(&secrets(0), &[], leak).is_empty());
}

#[test]
fn key_generation() {
    for b in [0, 3, 11] {
        check("new", b, &[], || {
            Keygen::new(&SEED, b, Vec::new()).map(Box::new)
        });
        let mut nodes = Vec::new();
        for threads in [1, 2] {
            let mut keygen = Keygen::new(&SEED, b, Vec::new()).unwrap();
            check("advance", b, &[], || keygen.advance(2, threads));
            nodes = keygen.nodes().to_vec();
        }
        check("resume", b, &[], || {
            Keygen::new(&SEED, b, nodes).map(Box::new)
        });
    }
}

#[test]
fn finish() {
    let mut keygen = Some(Keygen::new(&SEED, 3, Vec::new()).unwrap());
    keygen.as_mut().unwrap().advance(1, 1);
    let mut out = None;
    check("finish", 3, &[], || out = keygen.take().unwrap().finish(0));
    // Also when the signer is dropped inside, for another public key.
    let public = out.unwrap().0;
    for public in [public, [0; 40]] {
        let mut keygen = Some(Keygen::new(&SEED, 3, Vec::new()).unwrap());
        keygen.as_mut().unwrap().advance(1, 1);
        let mut out = None;
        check("finish_registered", 3, &[], || {
            out = keygen.take().unwrap().finish_registered(&public, 0);
        });
        assert_eq!(out.is_some(), public != [0; 40]);
    }
}

#[test]
fn signing() {
    let m = &[7; 40];
    let key = keygen(&SEED, 3).unwrap().1;
    let public = &scheme::sign(&key, 7, m).unwrap();
    check("scheme::sign", 3, public, || {
        scheme::sign(&key, 7, m).unwrap()
    });
    let mut signer = Signer::new(key, 0);
    check("prepare", 3, &[], || signer.prepare(7));
    check("sign", 3, public, || signer.sign(7, m).unwrap());
    check("sign again", 3, public, || {
        signer.sign_again_at_used_leaf(7, m).unwrap()
    });
}

#[test]
fn simple_key_generation() {
    let mut key = None;
    check("keygen", 3, &[], || key = keygen(&SEED, 3));
}

/// Keys that keep nodes below the height of a batch, and above it.
#[test]
fn vrf() {
    for last in [5, 5000, (1 << 22) - 1] {
        let secrets = &vrf_secrets((last as u64 / 1024 + 1).min(80));
        let new = |nodes| vrf::Keygen::new(&SEED, 0, last, nodes).map(Box::new);
        check_for(secrets, "new", &[], || new(Vec::new()));
        let mut nodes = Vec::new();
        for threads in [1, 2] {
            let mut keygen = new(Vec::new()).unwrap();
            check_for(secrets, "advance", &[], || keygen.advance(3, threads));
            nodes = keygen.nodes().to_vec();
        }
        check_for(secrets, "resume", &[], || new(nodes.clone()));
        let mut keygen = *new(nodes).unwrap();
        keygen.advance(usize::MAX, 4);
        let mut out = None;
        check_for(secrets, "finish", &[], || out = keygen.finish());
        let mut key = out.unwrap();
        let (root, cache) = (key.root(), key.to_bytes());
        check_for(secrets, "prepare", &[], || key.prepare(3));
        let proof = key.prove(3).unwrap();
        check_for(secrets, "prove", &proof, || key.prove(3));
        let ends = [key.prove(0).unwrap(), key.prove(last).unwrap()].concat();
        let mut out = None;
        check_for(secrets, "from_bytes", &ends, || {
            out = vrf::Key::from_bytes(&SEED, &root, &cache);
        });
    }
}
