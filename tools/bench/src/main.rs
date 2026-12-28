//! The time of each operation of one library: `cargo run --release --features libxmss`, or `leanvm`, or
//! `eth` for eth-xmss-vrf. All use the same keys and messages, so all try the same number of randomizers.
//! `THREADS` sets the threads of libxmss (all by default); leanVM uses one, and eth-xmss-vrf all that it
//! may use: limit them with `taskset`, or `SMALL=1` makes keys of the size that it gives to one thread.
//! Every time is the best of several runs, in microseconds. Use an idle machine.

use std::hint::black_box;
use std::time::Instant;

const SEED: [u8; 32] = [3; 32];
const SLOT: u32 = 12345;

/// Prints the best time of `runs`, for each of the `n` things that one run does.
fn best<T>(name: &str, runs: usize, n: u32, mut f: impl FnMut() -> T) {
    let time = (0..runs).map(|_| {
        let start = Instant::now();
        black_box(f());
        start.elapsed().as_secs_f64() * 1e6
    });
    println!(
        "| {name} | {:.3} |",
        time.fold(f64::MAX, f64::min) / f64::from(n)
    );
}

fn small() -> bool {
    std::env::var("SMALL").is_ok()
}

fn messages() -> [[u8; 40]; 64] {
    std::array::from_fn(|i| [i as u8; 40])
}

/// Hides the inputs from the compiler, and times what every library has.
fn operations<K, S, P>(
    keygen: impl Fn(&[u8; 32], u32) -> K,
    prepare: impl Fn(K) -> (P, K),
    sign: impl Fn(&mut K, u32, &[u8; 40]) -> S,
    verify: impl Fn(&P, &[u8; 40], &S) -> bool,
    bytes: impl Fn(&S) -> Vec<u8>,
) -> (P, Vec<S>) {
    let b = if small() { 10 } else { 16 };
    best("key generation, a leaf", 5, 1 << b, || {
        keygen(black_box(&SEED), b)
    });
    let (public, mut key) = prepare(keygen(&SEED, 13));
    let messages = messages();
    // The time of a signature is mostly luck, so this is the average of 64 of them.
    best("signing, average of 64", 5, 64, || {
        for (e, m) in messages.iter().enumerate() {
            black_box(sign(&mut key, e as u32, black_box(m)));
        }
    });
    let signed: Vec<S> = messages
        .iter()
        .enumerate()
        .map(|(e, m)| sign(&mut key, e as u32, m))
        .collect();
    best("verification", 300, 64, || {
        for (m, s) in messages.iter().zip(&signed) {
            assert!(verify(black_box(&public), black_box(m), black_box(s)));
        }
    });
    // The same number for each library, or they do not do the same thing.
    let sum = signed
        .iter()
        .flat_map(bytes)
        .fold(0u64, |h, x| h.wrapping_mul(31).wrapping_add(x.into()));
    println!("| signatures | {sum:x} |");
    (public, signed)
}

fn vrf_slots() -> u32 {
    if small() { 1 << 16 } else { 1 << 22 }
}

#[cfg(feature = "libxmss")]
fn main() {
    use libxmss::signer::{Claim, Keygen, verify, verify_batch};

    let threads = std::env::var("THREADS").ok().and_then(|n| n.parse().ok());
    let threads = threads.unwrap_or(std::thread::available_parallelism().map_or(1, |n| n.get()));
    let (public, signed) = operations(
        |seed, b| {
            let mut keygen = Keygen::new(seed, b, Vec::new()).unwrap();
            keygen.advance(usize::MAX, threads);
            keygen.finish(0).unwrap()
        },
        |(public, signer)| {
            let mut signer = signer.with_threads(threads);
            signer.prepare(0);
            (public, (public, signer))
        },
        |(_, signer), e, m| signer.sign_again_at_used_leaf(e, m).unwrap(),
        |public, m, s| verify(public, m, s),
        |s| s.to_vec(),
    );
    let messages = messages();
    let claims: Vec<Claim> = messages
        .iter()
        .zip(&signed)
        .map(|(m, s)| Claim::new(&public, m, s).unwrap())
        .collect();
    best("verification, in batches of 64", 300, 64, || {
        verify_batch(black_box(&claims))
    });

    use libxmss::vrf;
    let key = |slots: u32| {
        let mut keygen = vrf::Keygen::new(black_box(&SEED), 0, slots - 1, Vec::new()).unwrap();
        keygen.advance(usize::MAX, threads);
        keygen.finish().unwrap()
    };
    let slots = vrf_slots();
    best("VRF key generation, a slot", 5, slots, || key(slots));
    let mut key = key(1 << 20);
    best("VRF proof, of 2^20 slots", 100, 1, || {
        key.prove(black_box(SLOT)).unwrap()
    });
    let (root, proof) = (key.root(), key.prove(SLOT).unwrap());
    best("VRF verification", 5000, 1, || {
        assert!(vrf::verify(
            black_box(&root),
            SLOT.into(),
            black_box(&proof)
        ))
    });
    let claims = [vrf::Claim::new(&root, SLOT.into(), &proof).unwrap(); 64];
    best("VRF verification, in batches of 64", 300, 64, || {
        vrf::verify_batch(black_box(&claims))
    });
}

#[cfg(feature = "leanvm")]
fn main() {
    use lean_vrf::{VrfKey, verify_vrf_proof};
    use lean_xmss::LeanXmssExpandedSecretKey;

    operations(
        |seed, b| LeanXmssExpandedSecretKey::pruned(seed, b).unwrap(),
        |key| (key.public_key(), key),
        |key, e, m| lean_xmss::sign(key, m, e),
        lean_xmss::verify,
        |s| s.to_bytes().to_vec(),
    );
    let slots = vrf_slots();
    best("VRF key generation, a slot", 5, slots, || {
        VrfKey::pruned(black_box(SEED), 0..=slots - 1)
    });
    let key = VrfKey::pruned(SEED, 0..=(1 << 20) - 1).unwrap();
    best("VRF proof, of 2^20 slots", 100, 1, || {
        key.proof(black_box(SLOT))
    });
    let (root, proof) = (key.root(), key.proof(SLOT).unwrap());
    best("VRF verification", 5000, 1, || {
        assert!(verify_vrf_proof(
            black_box(&root),
            SLOT.into(),
            black_box(&proof)
        ))
    });
}

#[cfg(feature = "eth")]
fn main() {
    use eth_xmss_vrf::{vrf, xmss};

    operations(
        |seed, b| xmss::SecretKey::from_seed(seed, b).unwrap(),
        |key| (key.public_key(), key),
        |key, e, m| key.sign(m, e).unwrap(),
        |public, m, s| public.verify(m, s).is_ok(),
        |s| s.to_bytes().to_vec(),
    );
    let slots = vrf_slots();
    best("VRF key generation, a slot", 5, slots, || {
        vrf::SecretKey::from_seed(black_box(&SEED), 0..=slots - 1).unwrap()
    });
    let key = vrf::SecretKey::from_seed(&SEED, 0..=(1 << 20) - 1).unwrap();
    best("VRF proof, of 2^20 slots", 100, 1, || {
        key.prove(black_box(SLOT)).unwrap()
    });
    let (root, proof) = (key.public_key(), key.prove(SLOT).unwrap());
    best("VRF verification", 5000, 1, || {
        assert!(
            black_box(&root)
                .verify(SLOT.into(), black_box(&proof))
                .is_ok()
        )
    });
}
