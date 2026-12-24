//! The fast API against the scalar one, whatever the order of the calls.

use libxmss::scheme;
use libxmss::signer::{Claim, Keygen, Refused, Signer, verify, verify_batch};

fn keygen(seed: &[u8; 32], b: u32) -> (scheme::PublicKey, Signer) {
    let mut keygen = Keygen::new(seed, b, Vec::new()).unwrap();
    keygen.advance(usize::MAX, 4);
    keygen.finish(0).unwrap()
}

#[test]
fn keys_and_signatures() {
    for b in [0, 1, 5, 9, 10, 11, 12] {
        let seed = [b as u8; 32];
        let (public, mut signer) = keygen(&seed, b);
        let (scalar_public, secret) = scheme::keygen(&seed, b).unwrap();
        assert_eq!(public, scalar_public, "b = {b}");
        let last = ((1u64 << b) - 1) as u32;
        // Back and forth between blocks, and repeated: the cache must not show.
        for (i, e) in [last, 0, last / 2, last, 0, 0].into_iter().enumerate() {
            let m = [e as u8 ^ 0x5a; 40];
            signer = signer.with_threads(1 + i % 3 * 3);
            let ours = signer.sign_again_at_used_leaf(e, &m).unwrap();
            assert_eq!(
                ours,
                scheme::sign(&secret, e, &m).unwrap(),
                "b = {b}, e = {e}"
            );
            assert!(verify(&public, &m, &ours));
            assert!(!verify(&public, &[0; 40], &ours));
        }
    }
}

#[test]
fn a_leaf_index_signs_once() {
    let (_, mut signer) = keygen(&[1; 32], 2);
    let m = [7; 40];
    let first = signer.sign(1, &m).unwrap();
    assert_eq!(signer.next_leaf(), 2);
    assert_eq!(signer.sign(1, &m), Err(Refused::Used));
    assert_eq!(signer.sign(0, &m), Err(Refused::Used));
    assert_eq!(signer.sign_again_at_used_leaf(1, &m), Ok(first));
    assert_eq!(signer.sign(4, &m), Err(Refused::OutOfRange));
    assert!(signer.sign(3, &m).is_ok());
    assert_eq!(signer.next_leaf(), 4);
}

/// A signer made again from the stored nodes goes on where the last one stopped.
#[test]
fn a_restart_does_not_reuse_leaf_indices() {
    let mut keygen = Keygen::new(&[4; 32], 11, Vec::new()).unwrap();
    keygen.advance(usize::MAX, usize::MAX);
    let nodes = keygen.nodes().to_vec();
    let (public, mut signer) = keygen.finish(0).unwrap();
    signer.sign(5, &[1; 40]).unwrap();
    let stored = signer.next_leaf();
    drop(signer);
    let keygen = Keygen::new(&[4; 32], 11, nodes).unwrap();
    let (again, mut signer) = keygen.finish(stored).unwrap();
    assert_eq!(again, public);
    assert_eq!(signer.sign(5, &[2; 40]), Err(Refused::Used));
    let signature = signer.sign(6, &[2; 40]).unwrap();
    assert!(verify(&public, &[2; 40], &signature));
}

/// Stopped after every node, and started again from what was stored.
#[test]
fn key_generation_resumes() {
    let seed = [9; 32];
    let mut nodes = Vec::new();
    loop {
        let mut keygen = Keygen::new(&seed, 12, nodes).unwrap();
        keygen.advance(1, 1);
        if keygen.left() == 0 {
            assert_eq!(
                keygen.finish(0).unwrap().0,
                scheme::keygen(&seed, 12).unwrap().0
            );
            break;
        }
        nodes = keygen.nodes().to_vec();
        assert!(keygen.finish(0).is_none());
    }
    assert!(Keygen::new(&seed, 12, vec![[0; 20]; 5]).is_none());
    let mut keygen = Keygen::new(&seed, 12, Vec::new()).unwrap();
    keygen.advance(2, 1);
    let nodes = keygen.nodes().to_vec();
    assert!(Keygen::new(&seed, 13, nodes.clone()).is_none());
    assert!(Keygen::new(&[8; 32], 12, nodes.clone()).is_none());
    assert!(Keygen::new(&seed, 12, nodes).is_some());
    assert!(Keygen::new(&seed, 33, Vec::new()).is_none());
}

#[test]
fn batches() {
    let (public, mut signer) = keygen(&[2; 32], 5);
    let signed: Vec<_> = (0..19u8)
        .map(|i| ([i; 40], signer.sign(i as u32, &[i; 40]).unwrap()))
        .collect();
    let mut batch: Vec<Claim> = signed
        .iter()
        .map(|(m, signature)| Claim::new(&public, m, signature).unwrap())
        .collect();
    assert_eq!(verify_batch(&batch), vec![true; 19]);
    batch[3] = Claim::new(&public, &[0; 40], &signed[3].1).unwrap();
    batch[18] = Claim::new(&public, &signed[18].0, &signed[0].1).unwrap();
    let expected: Vec<bool> = (0..19).map(|i| i != 3 && i != 18).collect();
    assert_eq!(verify_batch(&batch), expected);
    assert!(verify_batch(&[]).is_empty());
}
