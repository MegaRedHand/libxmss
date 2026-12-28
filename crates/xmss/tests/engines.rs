//! Every engine that this CPU has, against the scalar code. The run prints which ones those are.

use libxmss::dispatch::{Claim, Counter, Engine, digest_block, hash_of, level_start};
use libxmss::hash::Hash;
use libxmss::sponge::Sponge;
use libxmss::vrf::{self, Value};
use libxmss::{scheme, tree, wots};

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
        // No further than needed: a wrong search then ends soon.
        let c = engine.search(&template, r0, 0, 1 << 21);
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

/// Two codewords in a row, found by trying: a kernel sees both at once, and must return the first.
fn check_least(engine: Engine) {
    let block = digest_block(&[3; 20], &[5; 20], &[9; 40], 196);
    let r = Counter::new(&[0; 20]);
    let c = 52_901_285;
    for before in 0..8 {
        assert_eq!(engine.search(&block, r, c - before, c + 9), c);
    }
    assert_eq!(engine.search(&block, r, c + 1, c + 9), c + 1);
    // A range that ends within a kernel's lanes.
    for to in c - 8..=c {
        assert_eq!(engine.search(&block, r, c - 9, to), to);
    }
}

fn shake(parts: &[&[u8]]) -> Value {
    let sponge = Sponge::new();
    parts.iter().fold(sponge, |s, x| s.absorb(x)).shake256()
}

/// The secrets and the leaves of a batch, by the scalar sponge.
fn vrf_batch(seed: &[u8; 32], batch: u64) -> (Vec<Value>, Vec<Value>) {
    let secrets: [u8; 40960] = Sponge::new()
        .absorb(b"VRF_SECRET")
        .absorb(seed)
        .absorb(&batch.to_le_bytes())
        .shake256();
    let secrets: Vec<Value> = secrets.chunks(40).map(|x| x.try_into().unwrap()).collect();
    let leaf = |(i, x): (usize, &Value)| {
        let slot = 1024 * batch + i as u64;
        shake(&[b"VRF_LEAF", x, &slot.to_le_bytes()])
    };
    let leaves = secrets.iter().enumerate().map(leaf).collect();
    (secrets, leaves)
}

fn check_vrf(engine: Engine) {
    let seed = std::array::from_fn(|i| 3 * i as u8 + 1);
    // The first batches, and the last ones of a tree.
    for first in [0, (1 << 22) - 8] {
        let roots = engine.vrf_roots(&seed, first);
        for (k, root) in roots.iter().take(engine.width()).enumerate() {
            let (secrets, mut level) = vrf_batch(&seed, first + k as u64);
            for (skip, count, wanted) in [(0, 1024, 1023), (5, 1, 0), (992, 32, 7), (17, 15, 14)] {
                let (secret, leaves) =
                    engine.vrf_leaves(&seed, first + k as u64, skip, count, wanted);
                assert_eq!(secret, secrets[skip + wanted]);
                assert_eq!(leaves, level[skip..skip + count]);
            }
            while level.len() > 1 {
                let above: Vec<Value> = level.chunks(2).map(|x| shake(&[&x[0], &x[1]])).collect();
                // Any number of pairs, as fewer than the lanes.
                for count in 0..above.len().min(20) {
                    assert_eq!(engine.vrf_pairs(&level[..2 * count]), above[..count]);
                }
                assert_eq!(engine.vrf_pairs(&level), above);
                level = above;
            }
            assert_eq!(*root, level[0]);
        }
    }

    let mut keygen = vrf::Keygen::new(&seed, 3, 40, Vec::new()).unwrap();
    keygen.advance(usize::MAX, 1);
    let mut key = keygen.finish().unwrap();
    let root = key.root();
    let mut random = 5;
    for round in 0..200 {
        let (mut claims, mut expected) = (Vec::new(), Vec::new());
        for _ in 0..1 + round % engine.width() {
            let at = 3 + next(&mut random) as u32 % 38;
            let (mut root, mut slot, mut proof) = (root, at as u64, key.prove(at).unwrap());
            let (byte, bit) = (next(&mut random) as usize, next(&mut random) % 64);
            let kind = next(&mut random) % 5;
            match kind {
                0 => root[byte % 40] ^= 1 << (bit % 8),
                1 => slot ^= 1 << bit,
                2 => proof[byte % 1320] ^= 1 << (bit % 8),
                _ => {}
            }
            claims.push(vrf::Claim::new(&root, slot, &proof).unwrap());
            // Only the slot's low 32 bits choose the sides, but its leaf has them all.
            expected.push(kind > 2);
        }
        expected.resize(8, false);
        assert_eq!(engine.vrf_verify(&claims)[..], expected);
    }
    // More claims than lanes, or none: the first proof must not vouch for the others.
    let proof = key.prove(9).unwrap();
    let valid = vrf::Claim::new(&root, 9, &proof).unwrap();
    assert_eq!(
        engine.vrf_verify(&vec![valid; engine.width() + 1]),
        [false; 8]
    );
    assert_eq!(engine.vrf_verify(&[]), [false; 8]);
}

/// The value of `name` in the specification's vectors.
fn vector(name: &str) -> Vec<u8> {
    let hex = include_str!("vectors/spec.txt")
        .lines()
        .find_map(|line| line.strip_prefix(name)?.strip_prefix(' '))
        .unwrap();
    (0..hex.len() / 2)
        .map(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

/// Signatures that a single check rejects.
fn check_each_check(engine: Engine) {
    let m: [u8; 40] = std::array::from_fn(|i| 0x21 + i as u8);
    let verify = |public: &[u8], m: &[u8], signature: &[u8]| {
        engine.verify(&[Claim::new(public, m, signature).unwrap()])[0]
    };
    // Only the sum of the digits is wrong.
    let high = vector("highPublicKey");
    assert!(verify(&high, &m, &vector("highSignature")));
    assert!(!verify(&high, &m, &vector("sum159Signature")));
    assert!(!verify(&high, &m, &vector("sum161Signature")));

    // Only one bit of the root is wrong: signed for another root, with the values of the right key.
    let seed = [6; 32];
    let (public, secret) = scheme::keygen(&seed, 0).unwrap();
    let good = scheme::sign(&secret, 0, &m).unwrap();
    assert!(verify(&public, &m, &good));
    let p: Hash = public[..20].try_into().unwrap();
    for bit in [0, 63, 64, 127, 128, 159] {
        let mut other = public;
        other[20 + bit / 8] ^= 1 << (bit % 8);
        let root = other[20..].try_into().unwrap();
        let (r, x) = wots::randomizer(&p, &root, 0, &m, [0; 20]).unwrap();
        let mut signature = good;
        signature[4..24].copy_from_slice(&r);
        signature[24..1624].copy_from_slice(&wots::open(&p, &seed, 0, &x));
        assert!(!verify(&other, &m, &signature), "bit {bit}");
    }
}

/// Valid and damaged signatures, in batches of every size, against the scalar verifier.
fn check_verify(engine: Engine) {
    use scheme::{keygen, sign, verify as scalar};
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
    for (public, m, signature) in [
        (39, 40, 2264),
        (41, 40, 2264),
        (40, 39, 2264),
        (40, 41, 2264),
        (40, 40, 2263),
        (40, 40, 2265),
    ] {
        assert!(Claim::new(&vec![0; public], &vec![0; m], &vec![0; signature]).is_none());
    }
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
fn search_returns_the_least() {
    each(check_least);
}

#[test]
fn verify_needs_every_check() {
    each(check_each_check);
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
fn vrf_hashes() {
    each(check_vrf);
}

#[test]
fn detect_finds_the_widest() {
    let widest = Engine::available().into_iter().max_by_key(|e| e.width());
    assert_eq!(Some(Engine::detect()), widest);
}
