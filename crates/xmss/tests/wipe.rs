//! Dropping a key overwrites its secrets.
#![allow(unsafe_code)]

use std::mem::MaybeUninit;

use libxmss::hash::{KEYS, address};
use libxmss::scheme::{SecretKey, keygen};
use libxmss::signer::{Keygen, Signer};
use libxmss::sponge::Sponge;
use libxmss::vrf;

/// Whether `secret` is in the memory of `value` before and after it is dropped.
fn before_and_after<T>(value: T, secret: &[u8; 32]) -> (bool, bool) {
    let mut place = Box::new(MaybeUninit::new(value));
    let start = place.as_ptr().cast::<u8>();
    let found = || {
        // SAFETY: the memory belongs to `place` all along. Volatile, as its value may be gone.
        let bytes: Vec<u8> = (0..size_of::<T>())
            .map(|i| unsafe { start.add(i).read_volatile() })
            .collect();
        bytes.windows(32).any(|x| x == secret)
    };
    let before = found();
    // SAFETY: it holds a value, and is not used as one again.
    unsafe { place.assume_init_drop() };
    (before, found())
}

// Miri rejects reading the padding of a value.
#[cfg_attr(miri, ignore)]
#[test]
fn seeds_do_not_outlive_their_keys() {
    let seed: [u8; 32] = std::array::from_fn(|i| i as u8 + 1);
    // The secret that the randomizers come from, as the specification derives it for `b = 0`.
    let derived: [u8; 52] = Sponge::new()
        .absorb(b"leanXMSS\0\0\0\0\0\0\0\0")
        .absorb(&[0; 4])
        .absorb(&address(KEYS, 0, 0, 0))
        .absorb(&seed)
        .shake256();
    for x in [seed, derived[20..].try_into().unwrap()] {
        let secret = || -> SecretKey { keygen(&seed, 0).unwrap().1 };
        assert_eq!(before_and_after(secret(), &x), (true, false));
        assert_eq!(
            before_and_after(Signer::new(secret(), 0), &x),
            (true, false)
        );
        let keygen = Keygen::new(&seed, 0, Vec::new()).unwrap();
        assert_eq!(before_and_after(keygen, &x), (true, false));
    }
    let vrf_keygen = || {
        let mut keygen = vrf::Keygen::new(&seed, 0, 1, Vec::new()).unwrap();
        keygen.advance(2, 1);
        keygen
    };
    assert_eq!(before_and_after(vrf_keygen(), &seed), (true, false));
    let key = vrf_keygen().finish().unwrap();
    assert_eq!(before_and_after(key, &seed), (true, false));
}

/// The unsafe code of a small key, for Miri: every engine it can run, and what dropping does.
#[test]
fn a_small_key() {
    let mut keygen = Keygen::new(&[5; 32], 0, Vec::new()).unwrap();
    keygen.advance(1, 2);
    assert_eq!(
        keygen.finish(0).unwrap().0,
        libxmss::scheme::keygen(&[5; 32], 0).unwrap().0
    );
    let mut keygen = vrf::Keygen::new(&[5; 32], 1, 2, Vec::new()).unwrap();
    keygen.advance(2, 2);
    let mut key = keygen.finish().unwrap();
    let proof = key.prove(2).unwrap();
    assert!(vrf::verify(&key.root(), 2, &proof));
}
