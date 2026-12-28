//! Runs the compiled Rust, the Aeneas model of it and the specification (`../lean/DiffTest.lean`) on
//! the same inputs. The three must agree.
//!
//! It tests what no theorem covers: that Charon and Aeneas translate the Rust into what it does.
//! The inputs are the same in every run.

use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

use libxmss::dispatch::Engine;
use libxmss::hash::{FRAME, KEYS, address};
use libxmss::keccak::keccak_f;
use libxmss::scheme::{keygen, sign, verify};
use libxmss::signer::{self, Claim, Keygen};
use libxmss::sponge::Sponge;
use libxmss::vrf;
use libxmss::wots::{digits, increment, is_codeword};

/// Lean checks one randomizer in about 10 ms, and a search takes 84,000 on average: the messages are
/// chosen among those that need at most this many.
const MAX_ATTEMPTS: usize = 40;

struct Rng(u64);

impl Rng {
    fn byte(&mut self) -> u8 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (self.0 >> 56) as u8
    }

    fn bytes(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| self.byte()).collect()
    }

    fn array<const L: usize>(&mut self) -> [u8; L] {
        std::array::from_fn(|_| self.byte())
    }
}

fn hex(x: &[u8]) -> String {
    if x.is_empty() {
        return "-".into();
    }
    x.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(x: &str) -> Vec<u8> {
    (0..x.len() / 2)
        .map(|i| u8::from_str_radix(&x[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

/// The lines for Lean, each with the answer of the Rust.
#[derive(Default)]
struct Cases(Vec<(String, String)>);

impl Cases {
    fn keccak_f(&mut self, x: &[u8]) {
        let state =
            std::array::from_fn(|i| u64::from_le_bytes(x[8 * i..8 * i + 8].try_into().unwrap()));
        let out: Vec<u8> = keccak_f(&state)
            .iter()
            .flat_map(|lane| lane.to_le_bytes())
            .collect();
        self.0.push((format!("keccak_f {}", hex(x)), hex(&out)));
    }

    fn sponges(&mut self, x: &[u8], y: &[u8]) {
        let digest: [u8; 32] = Sponge::new().absorb(x).absorb(y).keccak256();
        self.0
            .push((format!("keccak256 {} {}", hex(x), hex(y)), hex(&digest)));
        let out: [u8; 300] = Sponge::new().absorb(x).absorb(y).shake256();
        self.0
            .push((format!("shake256 {} {}", hex(x), hex(y)), hex(&out)));
    }

    fn verify(&mut self, public: &[u8], m: &[u8], signature: &[u8], valid: bool) {
        assert_eq!(verify(public, m, signature), valid);
        let line = format!("verify {} {} {}", hex(public), hex(m), hex(signature));
        self.0.push((line, valid.to_string()));
    }

    /// Key generation, then a signature. Returns both, `None` if either is refused.
    fn sign(
        &mut self,
        seed: &[u8; 32],
        b: u32,
        e: u32,
        m: &[u8; 40],
    ) -> Option<(Vec<u8>, Vec<u8>)> {
        let out = keygen(seed, b)
            .and_then(|(public, key)| Some((public.to_vec(), sign(&key, e, m)?.to_vec())));
        let bytes = out
            .as_ref()
            .map(|(public, signature)| [&public[..], signature].concat());
        self.0.push((
            format!("sign {} {b} {e} {}", hex(seed), hex(m)),
            hex(&bytes.unwrap_or_default()),
        ));
        out
    }
}

/// The fast API on the scalar engine and, where Lean has a model of it, on the vector one. Compiled,
/// `Keygen` and `Signer` always take the fastest engine: their answers must not depend on it.
impl Cases {
    fn fast_verify(&mut self, name: &str, claims: [(&[u8], &[u8], &[u8]); 2]) {
        let valid = if name == "vector" {
            let claims =
                claims.map(|(public, m, signature)| Claim::new(public, m, signature).unwrap());
            Engine::detect().verify(&claims)[..2].to_vec()
        } else {
            claims
                .map(|(public, m, signature)| signer::verify(public, m, signature))
                .to_vec()
        };
        let line: Vec<String> = claims
            .iter()
            .flat_map(|(public, m, signature)| [hex(public), hex(m), hex(signature)])
            .collect();
        self.0.push((
            format!("fast_verify {name} {}", line.join(" ")),
            format!("{valid:?}"),
        ));
    }

    fn fast_sign(&mut self, name: &str, seed: &[u8; 32], b: u32, e: u32, m: &[u8; 40]) {
        let mut keygen = Keygen::new(seed, b, Vec::new()).unwrap();
        keygen.advance(1, 1);
        let (public, mut signer) = keygen.finish(0).unwrap();
        let signature = signer.sign(e, m).unwrap();
        self.0.push((
            format!("fast_sign {name} {} {b} {e} {}", hex(seed), hex(m)),
            hex(&[&public[..], &signature].concat()),
        ));
    }
}

/// leanVRF, on the engines as above.
impl Cases {
    fn vrf(&mut self, name: &str, seed: &[u8; 32], range: (u32, u32), slot: u32) -> Vec<u8> {
        let mut keygen = vrf::Keygen::new(seed, range.0, range.1, Vec::new()).unwrap();
        keygen.advance(usize::MAX, 1);
        let mut key = keygen.finish().unwrap();
        let out = match key.prove(slot) {
            Some(proof) => [&key.root()[..], &proof].concat(),
            None => Vec::new(),
        };
        self.0.push((
            format!("vrf {name} {} {} {} {slot}", hex(seed), range.0, range.1),
            hex(&out),
        ));
        out
    }

    fn vrf_verify(&mut self, name: &str, claims: [(&[u8], u64, &[u8]); 2]) {
        let valid = if name == "vector" {
            let claims =
                claims.map(|(root, slot, proof)| vrf::Claim::new(root, slot, proof).unwrap());
            Engine::detect().vrf_verify(&claims)[..2].to_vec()
        } else {
            claims
                .map(|(root, slot, proof)| vrf::verify(root, slot, proof))
                .to_vec()
        };
        let line: Vec<String> = claims
            .iter()
            .map(|(root, slot, proof)| format!("{} {slot} {}", hex(root), hex(proof)))
            .collect();
        self.0.push((
            format!("vrf_verify {name} {}", line.join(" ")),
            format!("{valid:?}"),
        ));
    }
}

/// A message whose search at leaf `e` ends within `MAX_ATTEMPTS`, and if `carry` after the last byte
/// of the randomizer wraps around.
fn short_search(rng: &mut Rng, seed: &[u8; 32], b: u32, e: u32, carry: bool) -> [u8; 40] {
    let (public, _) = keygen(seed, b).unwrap();
    let (p, root): ([u8; 20], [u8; 20]) = (
        public[..20].try_into().unwrap(),
        public[20..].try_into().unwrap(),
    );
    let values: [u8; 52] = Sponge::new()
        .absorb(b"leanXMSS\0\0\0\0\0\0\0\0")
        .absorb(&((1u32 << b) - 1).to_be_bytes())
        .absorb(&address(KEYS, 0, 0, 0))
        .absorb(seed)
        .shake256();
    loop {
        let m = rng.array();
        let first: [u8; 20] = Sponge::new()
            .absorb(&values[20..])
            .absorb(&p)
            .absorb(&FRAME)
            .absorb(&m)
            .absorb(&e.to_be_bytes())
            .keccak256();
        let mut r = first;
        for _ in 0..MAX_ATTEMPTS {
            if is_codeword(&digits(&p, &root, e, &m, &r)) {
                if carry == (r[18] != first[18]) {
                    return m;
                }
                break;
            }
            r = increment(r);
        }
    }
}

fn cases() -> Vec<(String, String)> {
    let mut rng = Rng(1);
    let mut cases = Cases::default();

    cases.keccak_f(&[0; 200]);
    cases.keccak_f(&[0xff; 200]);
    for _ in 0..10 {
        cases.keccak_f(&rng.bytes(200));
    }

    for len in [0, 1, 7, 8, 9, 135, 136, 137, 271, 272, 273, 408] {
        let x = rng.bytes(len);
        let (x, y) = x.split_at(rng.byte() as usize % (len + 1));
        cases.sponges(x, y);
    }

    let vectors = include_str!("../../../crates/xmss/tests/vectors/spec.txt");
    let vector = |name: &str| {
        let line = vectors
            .lines()
            .find_map(|line| line.strip_prefix(name)?.strip_prefix(' '));
        unhex(line.unwrap())
    };
    let m: [u8; 40] = std::array::from_fn(|i| 0x21 + i as u8);
    let high = vector("highPublicKey");
    cases.verify(&high, &m, &vector("highSignature"), true);
    cases.verify(&high, &m, &vector("sum159Signature"), false);
    cases.verify(&high, &m, &vector("sum161Signature"), false);
    cases.verify(
        &vector("rootBitPublicKey"),
        &m,
        &vector("rootBitSignature"),
        false,
    );

    for (b, e) in [(0, 0), (1, 1), (2, 1), (3, 6)] {
        let seed = rng.array();
        let m = short_search(&mut rng, &seed, b, e, b % 2 == 1);
        let (public, signature) = cases.sign(&seed, b, e, &m).unwrap();
        cases.verify(&public, &m, &signature, true);
        if b == 3 {
            // A byte of the index, the randomizer, the first and the last chain, and the path.
            for at in [3, 23, 24, 1623, 1624, 2263] {
                let mut damaged = signature.clone();
                damaged[at] ^= 1 << (rng.byte() % 8);
                cases.verify(&public, &m, &damaged, false);
            }
            let longer = |x: &[u8]| [x, &[0]].concat();
            for (public, m, signature) in [
                (&public[..39], &m[..], &signature[..]),
                (&longer(&public), &m, &signature),
                (&public, &m[..39], &signature),
                (&public, &longer(&m), &signature),
                (&public, &m, &signature[..2263]),
                (&public, &m, &longer(&signature)),
                (&[], &[], &[]),
            ] {
                cases.verify(public, m, signature, false);
            }
        }
    }
    // The model of the vector engine in `../lean` is the one for Arm.
    let vector = cfg!(target_arch = "aarch64") && Engine::detect().width() == 2;
    let seed = rng.array();
    let m = short_search(&mut rng, &seed, 1, 1, true);
    let (public, key) = keygen(&seed, 1).unwrap();
    let signature = sign(&key, 1, &m).unwrap();
    let mut damaged = signature;
    damaged[700] ^= 4;
    for name in ["scalar", "vector"] {
        if name == "vector" && !vector {
            println!("no fast_sign or fast_verify on a vector engine: this CPU is not the model's");
            continue;
        }
        cases.fast_sign(name, &seed, 1, 1, &m);
        cases.fast_verify(name, [(&public, &m, &signature), (&public, &m, &damaged)]);
        // Across a batch of secrets, within one, and at the end of the tree.
        for (range, slot) in [
            ((1022, 1026), 1023),
            ((2, 4), 4),
            ((u32::MAX - 1, u32::MAX), u32::MAX),
        ] {
            let out = cases.vrf(name, &seed, range, slot);
            let (root, proof) = out.split_at(40);
            let mut damaged = proof.to_vec();
            damaged[700 + slot as usize % 600] ^= 4;
            let slot = slot as u64;
            cases.vrf_verify(name, [(root, slot, proof), (root, slot, &damaged)]);
            cases.vrf_verify(
                name,
                [(root, slot ^ 1, proof), (root, slot + (1 << 32), proof)],
            );
        }
    }
    assert!(cases.vrf("scalar", &seed, (2, 4), 5).is_empty());
    cases.vrf_verify(
        "scalar",
        [(&[0; 39], 0, &[0; 1320]), (&[0; 40], 0, &[0; 1321])],
    );

    let (seed, m) = (rng.array(), rng.array());
    assert!(cases.sign(&seed, 0, 1, &m).is_none());
    assert!(cases.sign(&seed, 33, 0, &m).is_none());
    cases.0
}

/// What `DiffTest.lean` answers to each line: the model, a tab and the specification.
fn ask_lean(lines: Vec<&str>) -> Vec<String> {
    let mut lean = Command::new("lake")
        .args(["env", "lean", "--run", "DiffTest.lean"])
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../lean"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("lake runs");
    let mut stdin = lean.stdin.take().unwrap();
    let input: String = lines.iter().map(|line| format!("{line}\n")).collect();
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
    let answers: Vec<String> = BufReader::new(lean.stdout.take().unwrap())
        .lines()
        .map(|line| line.unwrap())
        .collect();
    writer.join().unwrap().unwrap();
    assert!(lean.wait().unwrap().success());
    assert_eq!(answers.len(), lines.len(), "one answer for each line");
    answers
}

#[test]
fn the_rust_the_model_and_the_specification_agree() {
    /// Lean interprets, so several of them share the work. Each takes about 1 GB.
    const LEANS: usize = 6;
    let cases = cases();
    let answers: Vec<Vec<String>> = std::thread::scope(|scope| {
        let start = |i| {
            let lines = cases.iter().skip(i).step_by(LEANS);
            let lines = lines.map(|(line, _)| &line[..]).collect();
            scope.spawn(|| ask_lean(lines))
        };
        let running: Vec<_> = (0..LEANS).map(start).collect();
        running.into_iter().map(|x| x.join().unwrap()).collect()
    });
    let mut wrong = 0;
    for (i, (line, rust)) in cases.iter().enumerate() {
        let answer = &answers[i % LEANS][i / LEANS];
        let (model, spec) = answer.split_once('\t').expect("two answers");
        let what = &line[..line.len().min(100)];
        if (model, spec) == (rust, rust) {
            println!("agree: {what}");
        } else {
            wrong += 1;
            println!("DIFFER: {line}\n  Rust:  {rust}\n  model: {model}\n  spec:  {spec}");
        }
    }
    assert_eq!(wrong, 0, "of {} inputs", cases.len());
    println!("{} inputs", cases.len());
}
