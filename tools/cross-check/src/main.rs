//! Compares libxmss with leanVM's `lean_xmss` on random keys, messages, leaf indices and damaged
//! signatures: `cargo run --release -- [cases] [first case]`. With `--dump`, prints each case instead, for
//! `python.py` to compare with the specification's Python signer.

use lean_xmss::{LeanXmssExpandedSecretKey, LeanXmssPublicKey, LeanXmssSignature};
use libxmss::scheme::{keygen, sign, verify};

/// SplitMix64: the cases are the same on every run.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn bytes<const L: usize>(&mut self) -> [u8; L] {
        std::array::from_fn(|_| self.next() as u8)
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn main() {
    let mut arguments: Vec<String> = std::env::args().skip(1).collect();
    let dump = arguments.first().is_some_and(|a| a == "--dump");
    if dump {
        arguments.remove(0);
    }
    let number = |i: usize, default| arguments.get(i).map_or(default, |a| a.parse().unwrap());
    let (cases, first): (u64, u64) = (number(0, 20), number(1, 0));
    let mut accepted = 0;
    for case in first..first + cases {
        let mut random = Random(case << 32);
        let seed: [u8; 32] = random.bytes();
        let b = (random.next() % if dump { 4 } else { 13 }) as u32;
        let e = (random.next() % (1 << b)) as u32;
        let m: [u8; 40] = random.bytes();

        let (public, secret) = keygen(&seed, b).unwrap();
        let signature = sign(&secret, e, &m).unwrap();
        if dump {
            println!("{} {b} {e} {} {} {}", hex(&seed), hex(&m), hex(&public), hex(&signature));
            continue;
        }

        let theirs = LeanXmssExpandedSecretKey::pruned(&seed, b).unwrap();
        assert_eq!(public, theirs.public_key().to_bytes(), "public key, case {case}");
        assert_eq!(
            signature,
            lean_xmss::sign(&theirs, &m, e).to_bytes(),
            "signature, case {case}"
        );
        assert!(verify(&public, &m, &signature), "case {case}");

        for _ in 0..200 {
            let (mut key, mut m, mut signature) = (public, m, signature);
            let at = random.next() as usize;
            let change = random.next() as u8;
            match random.next() % 5 {
                0 => key[at % 40] ^= change,
                1 => m[at % 40] ^= change,
                2 => signature[at % 24] ^= change,
                _ => signature[at % 2264] ^= change,
            }
            let ours = verify(&key, &m, &signature);
            let theirs = lean_xmss::verify(
                &LeanXmssPublicKey::from_bytes(&key),
                &m,
                &LeanXmssSignature::from_bytes(&signature),
            );
            assert_eq!(ours, theirs, "verdict, case {case}");
            accepted += u64::from(ours);
        }
    }
    if !dump {
        println!("{cases} keys and signatures, {} verdicts ({accepted} valid): all equal", 200 * cases);
    }
}
