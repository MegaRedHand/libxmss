//! Every engine's verdicts against the scalar verifier's, on edits of valid signatures and on batches.
#![no_main]

use std::sync::OnceLock;

use libfuzzer_sys::fuzz_target;
use libxmss::dispatch::{Claim, Engine};
use libxmss::{scheme, signer};

type Signed = ([u8; 40], [u8; 40], [u8; 2264]);

fn signed() -> &'static Vec<Signed> {
    static SIGNED: OnceLock<Vec<Signed>> = OnceLock::new();
    SIGNED.get_or_init(|| {
        let (public, key) = scheme::keygen(&[1; 32], 2).unwrap();
        (0..4)
            .map(|e| (public, [e as u8; 40], scheme::sign(&key, e, &[e as u8; 40]).unwrap()))
            .collect()
    })
}

// Each 5 bytes of input: which signature, where to edit it (2 bytes), the byte to XOR, and whether the
// next edit is of the same signature.
fuzz_target!(|data: &[u8]| {
    let mut batch = Vec::new();
    let mut open = false;
    for edit in data.chunks_exact(5).take(64) {
        if !open {
            batch.push(signed()[edit[0] as usize % 4]);
        }
        let (public, m, signature) = batch.last_mut().unwrap();
        let at = u16::from_le_bytes([edit[1], edit[2]]) as usize % (40 + 40 + 2264);
        let byte = match at {
            0..40 => &mut public[at],
            40..80 => &mut m[at - 40],
            _ => &mut signature[at - 80],
        };
        *byte ^= edit[3];
        open = edit[4] % 2 == 1;
    }
    let expected: Vec<bool> = batch.iter().map(|(p, m, s)| scheme::verify(p, m, s)).collect();
    let claims: Vec<Claim> =
        batch.iter().map(|(p, m, s)| Claim::new(p, m, s).unwrap()).collect();
    assert_eq!(signer::verify_batch(&claims), expected);
    for engine in Engine::available() {
        for (claims, expected) in claims.chunks(engine.width()).zip(expected.chunks(engine.width())) {
            assert_eq!(&engine.verify(claims)[..claims.len()], expected, "{engine:?}");
        }
    }
    // Raw bytes, of any length.
    let (p, rest) = data.split_at(data.len().min(40));
    let (m, s) = rest.split_at(rest.len().min(40));
    assert_eq!(signer::verify(p, m, s), scheme::verify(p, m, s));
});
