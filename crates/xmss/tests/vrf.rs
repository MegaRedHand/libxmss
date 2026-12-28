//! leanVRF against the vectors, which leanVM made and the specifications agree with.

use libxmss::sponge::Sponge;
use libxmss::vrf::{Claim, Key, Keygen, Value, verify, verify_batch};

fn unhex(x: &str) -> Vec<u8> {
    (0..x.len() / 2)
        .map(|i| u8::from_str_radix(&x[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

/// The fields of the lines of one kind.
fn vectors(kind: &str) -> Vec<Vec<&'static str>> {
    include_str!("vectors/vrf.txt")
        .lines()
        .map(|line| line.split(' ').collect::<Vec<_>>())
        .filter(|fields| fields[0] == kind)
        .collect()
}

fn key(seed: &str, first: &str, last: &str, threads: usize) -> Key {
    let seed = unhex(seed).try_into().unwrap();
    let (first, last) = (first.parse().unwrap(), last.parse().unwrap());
    let mut keygen = Keygen::new(&seed, first, last, Vec::new()).unwrap();
    keygen.advance(usize::MAX, threads);
    keygen.finish().unwrap()
}

#[test]
fn keys() {
    for line in vectors("key") {
        let [_, seed, first, last, root, cache] = line[..] else {
            panic!()
        };
        let (root, cache): (Value, _) = (unhex(root).try_into().unwrap(), unhex(cache));
        for threads in [1, 3] {
            let key = key(seed, first, last, threads);
            assert_eq!(key.root(), root);
            assert_eq!(key.to_bytes(), cache);
        }
        let seed = unhex(seed).try_into().unwrap();
        assert!(Key::from_bytes(&seed, &root, &cache).is_some());
    }
}

#[test]
fn proofs() {
    for line in vectors("proof") {
        let [_, seed, first, last, slot, proof] = line[..] else {
            panic!()
        };
        let slot = slot.parse().unwrap();
        let mut key = key(seed, first, last, 1);
        let made = key.prove(slot).unwrap();
        assert_eq!(made[..], unhex(proof));
        assert_eq!(key.prove(slot), Some(made));
        assert!(verify(&key.root(), slot.into(), &made));
        let (first, last): (u32, u32) = (first.parse().unwrap(), last.parse().unwrap());
        for outside in [first.checked_sub(1), last.checked_add(1)]
            .into_iter()
            .flatten()
        {
            assert_eq!(key.prove(outside), None);
        }
    }
}

#[test]
fn verification() {
    let lines = vectors("verify");
    let mut claims = Vec::new();
    let mut expected = Vec::new();
    for line in &lines {
        let (root, proof) = (unhex(line[1]), unhex(line[3]));
        let (slot, valid) = (line[2].parse().unwrap(), line[4] == "true");
        assert_eq!(verify(&root, slot, &proof), valid);
        assert!(!verify(&root[1..], slot, &proof));
        assert!(!verify(&root, slot, &proof[1..]));
        assert!(!verify(&[&root[..], &[0]].concat(), slot, &proof));
        assert!(!verify(&root, slot, &[&proof[..], &[0]].concat()));
        claims.push(Claim::new(&root, slot, &proof).unwrap());
        expected.push(valid);
    }
    for count in 0..claims.len() {
        assert_eq!(verify_batch(&claims[..count]), expected[..count]);
    }
}

const SEED: [u8; 32] = [0x5a; 32];

/// The key that one call to `advance` makes.
fn whole(first: u32, last: u32) -> Key {
    let mut keygen = Keygen::new(&SEED, first, last, Vec::new()).unwrap();
    keygen.advance(usize::MAX, 4);
    assert_eq!(keygen.left(), 0);
    keygen.finish().unwrap()
}

/// A secret, by the scalar sponge.
fn secret(slot: u32) -> Vec<u8> {
    let batch: [u8; 40960] = Sponge::new()
        .absorb(b"VRF_SECRET")
        .absorb(&SEED)
        .absorb(&(slot as u64 / 1024).to_le_bytes())
        .shake256();
    batch[slot as usize % 1024 * 40..][..40].to_vec()
}

/// Keys that keep nodes below the height of a batch of secrets, at it and above it, with ends within batches
/// and at the end of the tree.
const RANGES: [(u32, u32); 6] = [
    (0, 700),
    (900, 70_000),
    (1000, 1_000_000),
    (3, (1 << 21) + 5),
    (1 << 20, (1 << 22) + 1023),
    (u32::MAX - 3_000_000, u32::MAX),
];

#[test]
fn stopped_and_resumed() {
    for (first, last) in RANGES {
        let expected = whole(first, last).to_bytes();
        let mut keygen = Keygen::new(&SEED, first, last, Vec::new()).unwrap();
        let mut steps = [0, 1, 2, 5, 64, 77, usize::MAX].into_iter();
        while keygen.left() > 0 {
            let (left, step) = (keygen.left(), steps.next().unwrap());
            keygen.advance(step, 1 + step % 3);
            assert_eq!(keygen.left(), left.saturating_sub(step));
            keygen = Keygen::new(&SEED, first, last, keygen.nodes().to_vec()).unwrap();
        }
        assert_eq!(keygen.finish().unwrap().to_bytes(), expected);
    }
}

/// Every proof has the slot's secret and verifies, whatever is at hand from the one before.
#[test]
fn any_order() {
    for (first, last) in RANGES {
        let mut key = whole(first, last);
        let root = key.root();
        let mut again = Key::from_bytes(&SEED, &root, &key.to_bytes()).unwrap();
        let middle = first + (last - first) / 2;
        for slot in [
            last,
            first,
            middle,
            middle + 1,
            first + 1,
            middle ^ 1,
            last - 1,
        ] {
            key.prepare(middle);
            key.prepare(last.wrapping_add(1));
            let proof = key.prove(slot).unwrap();
            assert_eq!(proof[..40], secret(slot));
            assert!(verify(&root, slot.into(), &proof));
            assert!(!verify(&root, slot as u64 ^ 1, &proof));
            assert!(!verify(&root, slot as u64 + (1 << 32), &proof));
            assert_eq!(again.prove(slot), Some(proof));
        }
    }
}

#[test]
fn refused() {
    assert!(Keygen::new(&SEED, 1, 0, Vec::new()).is_none());
    let mut keygen = Keygen::new(&SEED, 6, 900, Vec::new()).unwrap();
    keygen.advance(keygen.left() - 1, 1);
    let nodes = keygen.nodes().to_vec();
    assert!(keygen.finish().is_none());

    let resume = |nodes: &[Value]| Keygen::new(&SEED, 6, 900, nodes.to_vec());
    let mut all = resume(&nodes).unwrap();
    all.advance(9, 1);
    assert_eq!(all.nodes().len(), nodes.len() + 1);
    assert!(resume(all.nodes()).is_some());
    assert!(resume(&[all.nodes(), &nodes[..1]].concat()).is_none());
    // Each word of the first node is compared.
    for at in [0, 8, 16, 24, 39] {
        let mut wrong = nodes.clone();
        wrong[0][at] ^= 1;
        assert!(resume(&wrong).is_none());
    }
    assert!(Keygen::new(&[1; 32], 6, 900, nodes).is_none());

    let key = all.finish().unwrap();
    let (root, bytes) = (key.root(), key.to_bytes());
    let read = |bytes: &[u8]| Key::from_bytes(&SEED, &root, bytes).is_some();
    assert!(read(&bytes));
    for len in [0, 7, 8, 48, bytes.len() - 40, bytes.len() - 1] {
        assert!(!read(&bytes[..len]));
    }
    assert!(!read(&[&bytes[..], &[0; 40]].concat()));
    for at in [0, 3, 4, 7, 8, bytes.len() - 1] {
        let mut wrong = bytes.clone();
        wrong[at] ^= 1;
        assert!(!read(&wrong), "byte {at}");
    }
    assert!(Key::from_bytes(&SEED, &[0; 40], &bytes).is_none());
    // Another seed makes other nodes outside of the range, so another root.
    assert!(Key::from_bytes(&[1; 32], &root, &bytes).is_none());
}

/// Over all slots no node is made from the seed, so only the proofs tell that the seed is another one.
#[test]
fn a_cache_of_another_seed() {
    let mut level: Vec<Value> = (0..1u32 << 16)
        .map(|i| std::array::from_fn(|j| i.to_le_bytes()[j % 4]))
        .collect();
    let cache = [&[0; 4][..], &[0xff; 4], &level.concat()].concat();
    while level.len() > 1 {
        let above = level.chunks(2);
        level = above
            .map(|x| Sponge::new().absorb(&x[0]).absorb(&x[1]).shake256())
            .collect();
    }
    assert!(Key::from_bytes(&SEED, &level[0], &cache).is_none());
}

/// Wrong nodes after the first make another key, whose calls all return.
#[test]
fn resumed_from_wrong_nodes() {
    let mut keygen = Keygen::new(&SEED, 0, 70_000, Vec::new()).unwrap();
    keygen.advance(5, 1);
    let mut nodes = keygen.nodes().to_vec();
    nodes[3] = [0; 40];
    let mut keygen = Keygen::new(&SEED, 0, 70_000, nodes).unwrap();
    keygen.advance(usize::MAX, 2);
    let mut key = keygen.finish().unwrap();
    let root = key.root();
    assert_ne!(root, whole(0, 70_000).root());
    let proof = key.prove(70_000).unwrap();
    assert!(verify(&root, 70_000, &proof));
    assert_eq!(key.to_bytes().len(), 8 + 40 * (70_000 / 512 + 1));
}
