//! Asked for several threads on a system that starts none, the results are the same.

use libxmss::signer::{Keygen, verify};
use libxmss::vrf;

#[test]
#[cfg_attr(miri, ignore)]
fn no_thread_starts() {
    // No system has this much memory for a stack.
    let run = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--ignored", "--exact", "signs", "--test-threads=1"])
        .env("RUST_MIN_STACK", "4000000000000000000")
        .output()
        .unwrap();
    assert!(run.status.success(), "{run:?}");
    assert!(String::from_utf8_lossy(&run.stdout).contains("1 passed"));
}

#[test]
#[ignore = "run by the other test, where no thread can start"]
fn signs() {
    assert!(std::thread::Builder::new().spawn(|| ()).is_err());
    let mut keygen = Keygen::new(&[3; 32], 12, Vec::new()).unwrap();
    keygen.advance(usize::MAX, 4);
    let (public, signer) = keygen.finish(0).unwrap();
    let signature = signer.with_threads(4).sign(1, &[1; 40]).unwrap();
    assert!(verify(&public, &[1; 40], &signature));
    let mut keygen = vrf::Keygen::new(&[3; 32], 7, 4000, Vec::new()).unwrap();
    keygen.advance(usize::MAX, 4);
    let mut key = keygen.finish().unwrap();
    let proof = key.prove(2000).unwrap();
    assert!(vrf::verify(&key.root(), 2000, &proof));
}
