//! leanVRF keys and proofs of leanVM. `check.py` checks them with the Python of consensus-specs, and
//! `../lean/VrfVectors.lean` with the specification in Lean.
//!
//! ```text
//! key SEED FIRST LAST ROOT CACHE
//! proof SEED FIRST LAST SLOT PROOF
//! verify ROOT SLOT PROOF true|false
//! ```
//!
//! CACHE is what leanVM stores of a key: its slots, and the nodes of one height.

use lean_vrf::{VrfKey, VrfProof, VrfValue, verify_vrf_proof};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 32
    }
}

fn hex(x: &[u8]) -> String {
    x.iter().map(|b| format!("{b:02x}")).collect()
}

fn verify(root: &VrfValue, slot: u64, proof: &VrfProof) -> bool {
    let valid = verify_vrf_proof(root, slot, proof);
    println!(
        "verify {} {slot} {} {valid}",
        hex(root),
        hex(proof.as_flattened())
    );
    valid
}

fn shake40(parts: &[&[u8]]) -> VrfValue {
    let mut out = [0; 40];
    keccak256::shake256(parts, &mut out);
    out
}

/// The root that `proof` proves `slot` under, whatever slot it is.
fn root_of(slot: u64, proof: &VrfProof) -> VrfValue {
    let mut value = shake40(&[b"VRF_LEAF", &proof[0], &slot.to_le_bytes()]);
    for (z, sibling) in proof[1..].iter().enumerate() {
        value = if (slot >> z) & 1 == 0 {
            shake40(&[&value, sibling])
        } else {
            shake40(&[sibling, &value])
        };
    }
    value
}

fn main() {
    let mut rng = Rng(8530);
    let max = u32::MAX;
    // One slot; the edges of the tree; ranges in one secret batch, across two, of whole ones, and with
    // whole ones between two that are not.
    let ranges = [
        (0, 0),
        (max, max),
        (12_345, 12_345),
        (0, 1),
        (1, 2),
        (6, 12),
        (100, 199),
        (1_020, 1_027),
        (0, 1_023),
        (max - 2_047, max),
        (5_000, 8_500),
        (1 << 31, (1 << 31) + 4_095),
        ((1 << 31) - 700, (1 << 31) + 300),
    ];
    for (first, last) in ranges {
        let seed: [u8; 32] = std::array::from_fn(|_| rng.next() as u8);
        let key = VrfKey::pruned(seed, first..=last).unwrap();
        let root = key.root();
        println!(
            "key {} {first} {last} {} {}",
            hex(&seed),
            hex(&root),
            hex(&key.cache_to_bytes())
        );
        let count = (last - first) as u64 + 1;
        let mut slots = vec![
            first,
            last,
            first + (rng.next() % count) as u32,
            first + (rng.next() % count) as u32,
        ];
        slots.sort();
        slots.dedup();
        for slot in slots {
            let proof = key.proof(slot).unwrap();
            println!(
                "proof {} {first} {last} {slot} {}",
                hex(&seed),
                hex(proof.as_flattened())
            );
            assert!(verify(&root, slot.into(), &proof));
            if last > first && last - first > 7 {
                continue;
            }
            // Another slot; one that differs only above the tree; a damaged proof; a damaged root.
            assert!(!verify(&root, slot as u64 ^ 1, &proof));
            assert!(!verify(
                &root,
                slot as u64 + (1 << (32 + rng.next() % 32)),
                &proof
            ));
            let mut damaged = proof;
            damaged[(rng.next() % 33) as usize][(rng.next() % 40) as usize] ^=
                1 << (rng.next() % 8);
            assert!(!verify(&root, slot.into(), &damaged));
            let mut other = root;
            other[(rng.next() % 40) as usize] ^= 1 << (rng.next() % 8);
            assert!(!verify(&other, slot.into(), &proof));
        }
    }
    // The leaf commits to all 64 bits of the slot, and the path takes the lower 32: a slot past the tree is
    // not refused as such.
    for slot in [
        1 << 32,
        (1 << 32) + 5,
        (1 << 33) - 1,
        (1 << 63) + 0xdead_beef,
        u64::MAX,
    ] {
        let proof = std::array::from_fn(|_| std::array::from_fn(|_| rng.next() as u8));
        let root = root_of(slot, &proof);
        assert!(verify(&root, slot, &proof));
        assert!(!verify(&root, slot % (1 << 32), &proof));
    }
}
