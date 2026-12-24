//! Every engine that this CPU has, against the scalar code. The run prints which ones those are.

use libxmss::dispatch::{Claim, Counter, Engine, digest_block, hash_of, level_start};
use libxmss::hash::Hash;
use libxmss::{tree, wots};

fn next(x: &mut u64) -> u64 {
    *x ^= *x << 13;
    *x ^= *x >> 7;
    *x ^= *x << 17;
    *x
}

fn check_subtree(engine: Engine) {
    let (p, seed): (Hash, [u8; 32]) = ([0xab; 20], std::array::from_fn(|i| i as u8 * 7));
    for (height, first) in [(10, 0xffff_f800), (10, 0xffff_fc00), (3, 0), (1, 6), (0, 1)] {
        let mut out = Box::new([[0; 3]; 2048]);
        engine.subtree(&p, &seed, first, height, &mut out);
        let mut level = tree::leaves(&p, &seed, first, 1 << height);
        for z in 0..=height {
            let at = level_start(z);
            let ours: Vec<Hash> = out[at..at + (1 << (height - z))]
                .iter()
                .map(hash_of)
                .collect();
            assert_eq!(ours, level, "height {height}, level {z}");
            level = tree::level_above(&p, z + 1, first >> (z + 1), &level);
        }
    }
}

fn check_search(engine: Engine) {
    let (p, root, m) = ([3; 20], [5; 20], [9; 40]);
    for (case, first) in [[0x11; 20], [0xff; 20], [0; 20]].into_iter().enumerate() {
        let e = 77 + case as u32;
        let (r, _) = wots::randomizer(&p, &root, e, &m, first).unwrap();
        let template = digest_block(&p, &root, &m, e);
        let r0 = Counter::new(&first);
        let c = engine.search(&template, r0, 0, 1 << 32);
        let mut expected = first;
        (0..c).for_each(|_| expected = wots::increment(expected));
        assert_eq!(expected, r);
        assert_eq!(hash_of(&r0.plus(c)), r);
        assert_eq!(engine.search(&template, r0, 0, c), c);
        assert!(c == 0 || engine.search(&template, r0, 0, c - 1) == c - 1);
        assert_eq!(engine.search(&template, r0, c, c + 1), c);
    }
}

/// More claims than lanes, or none: the first signature must not vouch for the others.
fn check_refused_batches(engine: Engine) {
    let (public, secret) = libxmss::scheme::keygen(&[6; 32], 0).unwrap();
    let signature = libxmss::scheme::sign(&secret, 0, &[1; 40]).unwrap();
    let valid = || Claim::new(&public, &[1; 40], &signature).unwrap();
    let claims: Vec<Claim> = (0..=engine.width()).map(|_| valid()).collect();
    assert_eq!(engine.verify(&claims), [false; 8]);
    assert_eq!(engine.verify(&[]), [false; 8]);
    assert!(engine.verify(&claims[1..])[engine.width() - 1]);
}

/// Valid and damaged signatures, in batches of every size, against the scalar verifier.
fn check_verify(engine: Engine) {
    use libxmss::scheme::{keygen, sign, verify as scalar};
    let mut random = 99;
    let mut signed = Vec::new();
    for b in 0..3 {
        let seed = std::array::from_fn(|_| next(&mut random) as u8);
        let (public, secret) = keygen(&seed, b).unwrap();
        let m = std::array::from_fn(|_| next(&mut random) as u8);
        signed.push((public, m, sign(&secret, (1 << b) - 1, &m).unwrap()));
    }
    for round in 0..60 {
        let batch: Vec<_> = (0..1 + round % engine.width())
            .map(|_| {
                let (mut public, mut m, mut signature) = signed[next(&mut random) as usize % 3];
                let (at, bit) = (next(&mut random) as usize, 1 << (next(&mut random) % 8));
                match next(&mut random) % 6 {
                    0 => public[at % 40] ^= bit,
                    1 => m[at % 40] ^= bit,
                    2 => signature[at % 24] ^= bit,
                    3 => signature[at % 2264] ^= bit,
                    _ => {}
                }
                (public, m, signature)
            })
            .collect();
        let claims: Vec<Claim> = batch
            .iter()
            .map(|(public, m, signature)| Claim::new(public, m, signature).unwrap())
            .collect();
        let valid = engine.verify(&claims);
        for (k, (public, m, signature)) in batch.iter().enumerate() {
            assert_eq!(
                valid[k],
                scalar(public, m, signature),
                "round {round}, claim {k}"
            );
        }
    }
    assert!(Claim::new(&[0; 39], &[0; 40], &[0; 2264]).is_none());
    assert!(Claim::new(&[0; 40], &[0; 41], &[0; 2264]).is_none());
    assert!(Claim::new(&[0; 40], &[0; 40], &[0; 2263]).is_none());
}

fn check_open(engine: Engine) {
    let (p, seed) = ([8; 20], [4; 32]);
    let mut random = 5;
    for e in [0, 1, 0xdead_beef, u32::MAX] {
        let x = std::array::from_fn(|_| next(&mut random) as u8 % 4);
        let ours = engine.open(&p, &seed, e, &x);
        assert_eq!(ours, wots::open(&p, &seed, e, &x), "e = {e}");
    }
}

fn each(check: fn(Engine)) {
    for engine in Engine::available() {
        eprintln!("{engine:?}");
        check(engine);
    }
}

#[test]
fn subtree() {
    each(check_subtree);
}

#[test]
fn search() {
    each(check_search);
}

#[test]
fn open() {
    each(check_open);
}

#[test]
fn verify() {
    each(check_verify);
    each(check_refused_batches);
}

#[test]
fn detect_finds_the_widest() {
    let widest = Engine::available().into_iter().max_by_key(|e| e.width());
    assert_eq!(Some(Engine::detect()), widest);
}
