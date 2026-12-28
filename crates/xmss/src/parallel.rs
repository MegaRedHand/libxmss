//! The long computations, on several threads. Any number of threads gives the same result.
//!
//! No theorem covers this file: Aeneas does not model threads. Each thread only calls [`Engine`]
//! functions, which are proven, and takes its work from a counter. The calling thread works too, so
//! the result is right even if the system starts no thread at all.

use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;

use crate::dispatch::Engine;
use crate::hash::{Hash, Seed};
use crate::lanes::Counter;
use crate::signer::root;
use crate::vrf::{Tree, VALUE_LEN, Value};
use crate::wipe::WipeStack;

/// More threads than this gain nothing.
const MAX_THREADS: usize = 1024;

/// The randomizers a thread tries at a time.
const STEP: u64 = 1024;

/// Runs `work` on this thread and on up to `threads - 1` more, as many as the system starts. Each one zeroes
/// the stack that it used.
fn on_threads(threads: usize, work: impl Fn() + Sync) {
    let wiped = || {
        let _wipe = WipeStack;
        work();
    };
    thread::scope(|scope| {
        for _ in 1..threads.min(MAX_THREADS) {
            if thread::Builder::new().spawn_scoped(scope, wiped).is_err() {
                break;
            }
        }
        wiped();
    });
}

/// [`Engine::search`] from 0 on.
pub fn search(engine: Engine, threads: usize, block: &[u64; 17], r: Counter, to: u64) -> u64 {
    // Ranges are handed out in order, and a thread only drops one that starts after a randomizer already
    // found. So every range before the least one found has been searched to its end.
    let next = AtomicU64::new(0);
    let least = AtomicU64::new(to);
    on_threads(threads, || {
        loop {
            let from = next.fetch_add(STEP, Ordering::Relaxed);
            if from >= least.load(Ordering::Relaxed) {
                return;
            }
            let end = if to - from < STEP { to } else { from + STEP };
            let c = engine.search(block, r, from, end);
            if c < end {
                least.fetch_min(c, Ordering::Relaxed);
                return;
            }
        }
    });
    least.into_inner()
}

/// The nodes `from..to` of level `height`, each the root of its own subtree.
pub fn roots(
    engine: Engine,
    threads: usize,
    p: &Hash,
    seed: &Seed,
    height: u32,
    from: u32,
    to: u32,
) -> Vec<Hash> {
    let next = AtomicU64::new(from as u64);
    let out = Mutex::new(vec![[0; 20]; (to - from) as usize]);
    on_threads(threads.min((to - from) as usize), || {
        loop {
            let j = next.fetch_add(1, Ordering::Relaxed);
            if j >= to as u64 {
                return;
            }
            let node = root(engine, p, seed, height, j as u32);
            out.lock().unwrap()[(j - from as u64) as usize] = node;
        }
    });
    out.into_inner().unwrap()
}

/// [`Tree::nodes`], a few at a time.
pub fn vrf_nodes(
    engine: Engine,
    threads: usize,
    tree: &Tree,
    z: u32,
    from: u64,
    to: u64,
) -> Vec<Value> {
    let step = Tree::step(z);
    let next = AtomicU64::new(from);
    let out = Mutex::new(vec![[0; VALUE_LEN]; (to - from) as usize]);
    on_threads(threads.min((to - from).div_ceil(step) as usize), || {
        loop {
            let start = next.fetch_add(step, Ordering::Relaxed);
            if start >= to {
                return;
            }
            let nodes = tree.nodes(engine, z, start, to.min(start + step));
            let at = (start - from) as usize;
            out.lock().unwrap()[at..at + nodes.len()].copy_from_slice(&nodes);
        }
    });
    out.into_inner().unwrap()
}
