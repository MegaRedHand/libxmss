//! Any sequence of calls to a signer: its signatures are the scalar signer's, and `sign` never uses a
//! leaf index twice.
#![no_main]

use libfuzzer_sys::fuzz_target;
use libxmss::scheme;
use libxmss::signer::{Keygen, Refused, Signer, verify};

fuzz_target!(|data: &[u8]| {
    let [b, seed, calls @ ..] = data else { return };
    let (b, seed) = (*b as u32 % 5, [*seed; 32]);
    let (public, key) = scheme::keygen(&seed, b).unwrap();
    let mut keygen = Keygen::new(&seed, b, Vec::new()).unwrap();
    keygen.advance(1, 1);
    let nodes = keygen.nodes().to_vec();
    let (fast_public, mut signer) = keygen.finish(0).unwrap();
    assert_eq!(public, fast_public);
    let mut next = 0;
    // The calls sign, so few of them take a while already.
    for call in calls.chunks_exact(3).take(6) {
        let (e, m) = (call[1] as u32 % 20, [call[2]; 40]);
        match call[0] % 5 {
            0 => signer.prepare(e),
            1 => signer = signer.with_threads(call[1] as usize % 4),
            2 => {
                let again = signer.sign_again_at_used_leaf(e, &m);
                assert_eq!(again.ok(), scheme::sign(&key, e, &m));
                if e < 1 << b {
                    next = next.max(e as u64 + 1);
                }
            }
            3 if call[1] % 2 == 0 => {
                signer = Signer::new(scheme::keygen(&seed, b).unwrap().1, signer.next_leaf());
            }
            3 => {
                let keygen = Keygen::new(&seed, b, nodes.clone()).unwrap();
                signer = keygen.finish(signer.next_leaf()).unwrap().1;
            }
            _ => {
                let result = signer.sign(e, &m);
                if e >= 1 << b {
                    assert_eq!(result, Err(Refused::OutOfRange));
                } else if (e as u64) < next {
                    assert_eq!(result, Err(Refused::Used));
                } else {
                    let signature = result.unwrap();
                    assert_eq!(Some(signature), scheme::sign(&key, e, &m));
                    assert!(verify(&public, &m, &signature));
                    next = e as u64 + 1;
                }
            }
        }
        assert_eq!(signer.next_leaf(), next);
    }
});
