//! The vectors of the specification, `formal/Tests/Spec.lean`.

use std::collections::HashMap;

use libxmss::scheme::{SIGNATURE_LEN, keygen, sign, verify};

fn unhex(text: &str) -> Vec<u8> {
    (0..text.len() / 2)
        .map(|i| u8::from_str_radix(&text[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

fn vectors() -> HashMap<&'static str, Vec<u8>> {
    include_str!("vectors/spec.txt")
        .lines()
        .filter(|line| !line.starts_with('#'))
        .map(|line| line.split_once(' ').unwrap())
        .map(|(name, hex)| (name, unhex(hex)))
        .collect()
}

fn seed() -> [u8; 32] {
    std::array::from_fn(|i| 0x80 + i as u8)
}

fn message() -> [u8; 40] {
    std::array::from_fn(|i| 0x21 + i as u8)
}

#[test]
fn keys() {
    let v = vectors();
    for b in 0..3 {
        let (public, _) = keygen(&seed(), b).unwrap();
        assert_eq!(public[..], v[format!("key{b}").as_str()], "b = {b}");
    }
    assert!(keygen(&seed(), 33).is_none());
}

/// Two nodes at the cached level. The key is pinned in leanVM's tests.
#[test]
fn key_above_the_cached_level() {
    let (public, secret) = keygen(&seed(), 11).unwrap();
    let pinned = "3c5d7a8eb0e41f036aed1ec76e185e723f21e830e9e506e18562281c6583b70c4f58673ca9ad16a4";
    assert_eq!(public[..], unhex(pinned));
    for e in [0, 1023, 1024, 2047] {
        let signature = sign(&secret, e, &message()).unwrap();
        assert!(verify(&public, &message(), &signature), "e = {e}");
    }
    assert!(sign(&secret, 2048, &message()).is_none());
}

#[test]
fn signature_below_the_cached_level() {
    let v = vectors();
    let (_, secret) = keygen(&seed(), 2).unwrap();
    let m: [u8; 40] = v["smallMessage"][..].try_into().unwrap();
    assert_eq!(sign(&secret, 3, &m).unwrap()[..], v["smallSignature"]);
    assert!(verify(&v["key2"], &m, &v["smallSignature"]));
    assert!(sign(&secret, 4, &m).is_none());
}

#[test]
fn signature_at_the_cached_level() {
    let v = vectors();
    let (public, secret) = keygen(&seed(), 10).unwrap();
    assert_eq!(public[..], v["lowPublicKey"]);
    let signature = sign(&secret, 235, &message()).unwrap();
    assert_eq!(signature[..], v["lowSignature"]);
    assert_eq!(sign(&secret, 235, &message()).unwrap(), signature);
    assert!(sign(&secret, 1024, &message()).is_none());
}

#[test]
fn verifier_accepts_and_rejects() {
    let v = vectors();
    let m = message();
    for (key, signature, valid) in [
        ("lowPublicKey", "lowSignature", true),
        ("highPublicKey", "highSignature", true),
        ("highPublicKey", "sum159Signature", false),
        ("highPublicKey", "sum161Signature", false),
        ("rootBitPublicKey", "rootBitSignature", false),
        ("rootBitPublicKey", "highSignature", false),
    ] {
        assert_eq!(verify(&v[key], &m, &v[signature]), valid, "{signature}");
    }
}

/// Any one bit changed, in the key, the message or the signature, and any wrong length.
#[test]
fn verifier_binds_every_byte() {
    let v = vectors();
    let (key, m, signature) = (&v["lowPublicKey"], message().to_vec(), &v["lowSignature"]);
    assert!(verify(key, &m, signature));
    let flipped = |x: &[u8], i: usize| {
        let mut x = x.to_vec();
        x[i] ^= 1 << (i % 8);
        x
    };
    assert!((0..40).all(|i| !verify(&flipped(key, i), &m, signature)));
    assert!((0..40).all(|i| !verify(key, &flipped(&m, i), signature)));
    assert!((0..SIGNATURE_LEN).all(|i| !verify(key, &m, &flipped(signature, i))));

    let longer = |x: &[u8]| [x, &[0]].concat();
    assert!(!verify(&key[..39], &m, signature) && !verify(&longer(key), &m, signature));
    assert!(!verify(key, &m[..39], signature) && !verify(key, &longer(&m), signature));
    assert!(!verify(key, &m, &signature[..2263]) && !verify(key, &m, &longer(signature)));
    assert!(!verify(&[], &[], &[]));
}
