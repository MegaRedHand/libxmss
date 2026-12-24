//! The time of each operation: the best and the median of many runs. Measure on an idle machine.

use std::hint::black_box;
use std::time::Instant;

use libxmss::signer::{Claim, Keygen, verify, verify_batch};

fn measure(name: &str, runs: usize, per: f64, mut f: impl FnMut(usize)) {
    let mut times: Vec<f64> = (0..runs)
        .map(|i| {
            let start = Instant::now();
            f(i);
            start.elapsed().as_secs_f64() * 1e6 / per
        })
        .collect();
    times.sort_by(f64::total_cmp);
    println!(
        "{name:34} best {:10.1} us   median {:10.1} us",
        times[0],
        times[runs / 2]
    );
}

fn main() {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let seed = [3; 32];
    let mut keygen = Keygen::new(&seed, 14, Vec::new()).unwrap();
    let run = |keygen: &mut Keygen, threads| {
        let start = Instant::now();
        keygen.advance(8, threads);
        start.elapsed().as_secs_f64() * 1e6 / 8192.0
    };
    println!(
        "keygen, 1 thread                   {:10.2} us/leaf",
        run(&mut keygen, 1)
    );
    println!(
        "keygen, {threads:2} threads                 {:10.2} us/leaf",
        run(&mut keygen, threads)
    );
    let (public, mut signer) = keygen.finish(0).unwrap();

    measure("prepare 1,024 leaves", 6, 1.0, |i| {
        signer.prepare(1024 * i as u32)
    });
    let mut signed = Vec::new();
    for threads in [1, threads] {
        signer = signer.with_threads(threads);
        measure(&format!("sign, warm, {threads:2} threads"), 200, 1.0, |i| {
            let m = [i as u8; 40];
            let signature = signer.sign_again_at_used_leaf(5000 + i as u32, &m).unwrap();
            signed.push((m, signature));
        });
    }
    measure("verify", 2000, 1.0, |i| {
        let (m, signature) = &signed[i % 200];
        assert!(verify(&public, m, signature));
    });
    let batch: Vec<Claim> = signed[..64]
        .iter()
        .map(|(m, signature)| Claim::new(&public, m, signature).unwrap())
        .collect();
    measure("verify, in batches of 64", 200, 64.0, |_| {
        black_box(verify_batch(&batch));
    });
}
