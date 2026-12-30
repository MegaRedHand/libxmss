//! leanVRF: proofs of any key verify, every engine gives the scalar verdicts on damaged proofs, and any bytes
//! are taken as a key's cache or refused.
#![no_main]

use libfuzzer_sys::fuzz_target;
use libxmss::dispatch::Engine;
use libxmss::vrf::{Claim, Key, Keygen, PROOF_LEN, verify, verify_batch};

fuzz_target!(|data: &[u8]| {
    let [seed, at, first @ .., a, b] = data else { return };
    let seed = [*seed; 32];
    let word = |i: usize| first.get(i).copied().unwrap_or(0) as u32;
    // Over the borders of the batches of secrets, and up to the last slot.
    let start = match at % 3 {
        0 => word(0) * 16,
        1 => word(0) << 24 | word(1) * 8,
        _ => u32::MAX - word(0) * 16,
    };
    let last = start.saturating_add(word(2) * 8 + word(3) % 8);
    let mut keygen = Keygen::new(&seed, start, last, Vec::new()).unwrap();
    keygen.advance(1 + *a as usize % 3, 1 + *b as usize % 3);
    let mut keygen = Keygen::new(&seed, start, last, keygen.nodes().to_vec()).unwrap();
    keygen.advance(usize::MAX, 1);
    let mut key = keygen.finish().unwrap();
    let root = key.root();
    let mut cache = key.to_bytes();
    assert_eq!(Key::from_bytes(&seed, &root, &cache).unwrap().root(), root);

    let mut claims = Vec::new();
    let mut valid = Vec::new();
    for edit in first.chunks_exact(4).take(16) {
        let slot = start + (edit[0] as u32 * 9) % (last - start + 1);
        let mut proof = key.prove(slot).unwrap();
        assert!(verify(&root, slot.into(), &proof));
        proof[u16::from_le_bytes([edit[1], edit[2]]) as usize % PROOF_LEN] ^= edit[3];
        assert_eq!(verify(&root, slot.into(), &proof), edit[3] == 0);
        claims.push(Claim::new(&root, slot.into(), &proof).unwrap());
        valid.push(edit[3] == 0);
    }
    assert_eq!(verify_batch(&claims), valid);
    for engine in Engine::available() {
        for (claims, valid) in claims.chunks(engine.width()).zip(valid.chunks(engine.width())) {
            assert_eq!(&engine.vrf_verify(claims)[..claims.len()], valid, "{engine:?}");
        }
    }
    if last < u32::MAX {
        assert!(key.prove(last + 1).is_none());
    }

    // A damaged cache, and raw bytes: whatever key they give must answer.
    let i = word(1) as usize % cache.len();
    cache[i] ^= *a;
    for bytes in [&cache[..], &cache[..i], data] {
        if let Some(mut key) = Key::from_bytes(&seed, &root, bytes) {
            assert_eq!(key.root(), root);
            key.prove(start);
        }
    }
    assert_eq!(verify(data, start.into(), data), false);
});
