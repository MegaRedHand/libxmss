//! Each operation of libxmss beside leanVM's, on the same keys and messages, so both try the same number
//! of randomizers: `cargo run --release --bin bench`. `RAYON_NUM_THREADS` sets leanVM's threads and ours
//! (all of the machine's by default). Every time is the best of several runs. Use an idle machine.

use std::hint::black_box;
use std::time::Instant;

use lean_xmss::LeanXmssExpandedSecretKey;
use libxmss::signer::{Claim, Keygen, verify_batch};

const B: u32 = 13;
const SEED: [u8; 32] = [3; 32];

/// The best time of `runs`, in microseconds.
fn best(runs: usize, mut f: impl FnMut()) -> f64 {
    (0..runs)
        .map(|_| {
            let start = Instant::now();
            f();
            start.elapsed().as_secs_f64() * 1e6
        })
        .fold(f64::MAX, f64::min)
}

fn report(name: &str, ours: f64, theirs: f64) {
    println!("| {name} | {ours:.2} | {theirs:.2} | {:.2}x |", theirs / ours);
}

fn main() {
    let threads = std::env::var("RAYON_NUM_THREADS").ok().and_then(|n| n.parse().ok());
    let threads = threads.unwrap_or(std::thread::available_parallelism().map_or(1, |n| n.get()));
    println!("{threads} threads, microseconds\n\n| | libxmss | leanVM | |\n|---|---|---|---|");

    let keygen = || {
        let mut keygen = Keygen::new(&SEED, B, Vec::new()).unwrap();
        keygen.advance(usize::MAX, threads);
        keygen.finish(0).unwrap()
    };
    let leaves = f64::from(1u32 << B);
    let ours = best(5, || drop(black_box(keygen()))) / leaves;
    let theirs = best(5, || drop(black_box(LeanXmssExpandedSecretKey::pruned(&SEED, B)))) / leaves;
    report("key generation, for each leaf", ours, theirs);

    let (public, signer) = keygen();
    let mut signer = signer.with_threads(threads);
    let expanded = LeanXmssExpandedSecretKey::pruned(&SEED, B).unwrap();
    let their_public = expanded.public_key();
    assert_eq!(public, their_public.to_bytes());
    let messages: [[u8; 40]; 64] = std::array::from_fn(|i| [i as u8; 40]);
    signer.prepare(0);
    // The time of a signature is mostly luck, so this is the average of 64 of them.
    let ours = best(5, || {
        for (e, m) in messages.iter().enumerate() {
            black_box(signer.sign_again_at_used_leaf(e as u32, m).unwrap());
        }
    });
    let theirs = best(5, || {
        for (e, m) in messages.iter().enumerate() {
            black_box(lean_xmss::sign(&expanded, m, e as u32));
        }
    });
    report("signing, the average of 64", ours / 64.0, theirs / 64.0);

    let signed: Vec<_> = messages
        .iter()
        .enumerate()
        .map(|(e, m)| (m, signer.sign_again_at_used_leaf(e as u32, m).unwrap()))
        .collect();
    let their_signed: Vec<_> = messages
        .iter()
        .enumerate()
        .map(|(e, m)| (m, lean_xmss::sign(&expanded, m, e as u32)))
        .collect();
    for ((_, ours), (_, theirs)) in signed.iter().zip(&their_signed) {
        assert_eq!(*ours, theirs.to_bytes());
    }
    let theirs = best(200, || {
        for (m, signature) in &their_signed {
            assert!(lean_xmss::verify(&their_public, m, signature));
        }
    });
    let ours = best(200, || {
        for (m, signature) in &signed {
            assert!(libxmss::signer::verify(&public, *m, signature));
        }
    });
    report("verification, 1 thread", ours / 64.0, theirs / 64.0);
    let claims: Vec<Claim> =
        signed.iter().map(|(m, s)| Claim::new(&public, *m, s).unwrap()).collect();
    let ours = best(200, || drop(black_box(verify_batch(&claims))));
    report("verification in batches of 64, 1 thread", ours / 64.0, theirs / 64.0);
}
