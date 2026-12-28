//! Whether the time or the memory accesses of what handles the seed depend on it. `./run.sh` runs this
//! under Valgrind, which reports each branch and each address computed from memory marked as undefined;
//! the seed is marked so. With the argument `leak`, one branch depends on the seed, and must be reported.
//!
//! The search for the randomizer is not here: its time tells how many randomizers it tried, and from the
//! one in the signature that gives the first one tried. That is one output of a keyed hash, for this
//! message only. `docs/guarantees.md` lists it.

use std::arch::asm;
use std::hint::black_box;

use libxmss::dispatch::Engine;
use libxmss::signer::Keygen;
use libxmss::vrf;

/// Valgrind's client request on AArch64, as in its `valgrind.h`. Outside Valgrind it does nothing.
#[cfg(target_arch = "aarch64")]
fn request(kind: u64, x: *const u8, len: usize) -> u64 {
    let args = [kind, x as u64, len as u64, 0, 0, 0];
    let out: u64;
    unsafe {
        asm!(
            "ror x12, x12, #3",
            "ror x12, x12, #13",
            "ror x12, x12, #51",
            "ror x12, x12, #61",
            "orr x10, x10, x10",
            inout("x3") 0u64 => out,
            in("x4") args.as_ptr(),
            options(nostack)
        );
    }
    out
}

const RUNNING_ON_VALGRIND: u64 = 0x1001;
const MAKE_UNDEFINED: u64 = 0x4d43_0001;
const MAKE_DEFINED: u64 = 0x4d43_0002;

fn secret(x: &mut [u8]) {
    request(MAKE_UNDEFINED, x.as_ptr(), x.len());
}

fn public(x: &[u8]) {
    request(MAKE_DEFINED, x.as_ptr(), x.len());
}

fn main() {
    if request(RUNNING_ON_VALGRIND, std::ptr::null(), 0) == 0 {
        eprintln!("this only tests something under Valgrind: see run.sh");
        std::process::exit(2);
    }
    let mut seed = black_box([7; 32]);
    secret(&mut seed);
    if std::env::args().nth(1).as_deref() == Some("leak") && black_box(seed[3]) == 9 {
        eprintln!("leaked");
    }

    let p = [5; 20];
    let mut tree = Box::new([[0; 3]; 2048]);
    for engine in Engine::available() {
        println!("{engine:?}");
        engine.subtree(&p, &seed, 0, 3, &mut tree);
        let x = std::array::from_fn(|i| (i % 4) as u8);
        black_box(engine.open(&p, &seed, 6, &x));
    }
    for b in [0, 3] {
        let mut keygen = Keygen::new(&seed, b, Vec::new()).unwrap();
        keygen.advance(1, 1);
        let (key, _signer) = keygen.finish(0).unwrap();
        public(&key);
        assert_ne!(key, [0; 40]);
    }
    // Keys that keep nodes below the height of a batch of secrets, and above it.
    for last in [9, (1 << 21) + 5] {
        let mut keygen = vrf::Keygen::new(&seed, 3, last, Vec::new()).unwrap();
        keygen.advance(2, 1);
    }
    let mut keygen = vrf::Keygen::new(&seed, 3, 9, Vec::new()).unwrap();
    keygen.advance(usize::MAX, 1);
    let mut key = keygen.finish().unwrap();
    let (root, proof) = (key.root(), key.prove(5).unwrap());
    public(&root);
    public(&proof);
    assert!(vrf::verify(&root, 5, &proof));
}
