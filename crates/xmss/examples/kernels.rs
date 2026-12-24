//! Speed of each engine of this CPU: the best of many short runs, which other programs disturb least.

use std::hint::black_box;
use std::time::Instant;

use libxmss::dispatch::{Counter, Engine};

fn best(runs: usize, mut f: impl FnMut()) -> f64 {
    (0..runs)
        .map(|_| {
            let start = Instant::now();
            f();
            start.elapsed().as_nanos() as f64
        })
        .fold(f64::MAX, f64::min)
}

fn main() {
    let mut tree = Box::new([[0; 3]; 2048]);
    let mut block = [3; 17];
    block[2] = 0;
    for engine in Engine::available() {
        let leaf = best(1000, || {
            engine.subtree(black_box(&[1; 20]), &[2; 32], 0, 3, &mut tree);
        });
        let tries = best(300, || {
            black_box(engine.search(black_box(&block), Counter::new(&[0; 20]), 0, 1024));
        });
        println!(
            "{:16} leaf {:6.2} us   nonce {:6.1} ns",
            format!("{engine:?}"),
            leaf / 8e3,
            tries / 1024.0
        );
    }
}
