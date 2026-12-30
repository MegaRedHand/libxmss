# libxmss

[leanXMSS](https://github.com/ethereum/lean-xmss-specs) signatures in Rust, built to be as fast as
possible and proven in Lean to return exactly what the specification returns.

> [!WARNING]
> Early development: do not use this to protect anything. Every operation is proven equal to the specification, but
> nobody outside the project has reviewed the code or the proofs, and the leanXMSS scheme itself is still being
> audited.

leanXMSS is the hash-based, post-quantum signature scheme planned for Ethereum's consensus layer.
Its keys are **stateful**: each of a key's leaves may sign only one message, ever.

libxmss also has leanVRF, whose key gives one secret for each slot, with a proof: validators are to reveal
RANDAO with it.

## Use

```rust
use libxmss::signer::{Keygen, verify};

let mut keygen = Keygen::new(&seed, 18, Vec::new()).unwrap(); // 2^18 leaves
keygen.advance(usize::MAX, threads);
let nodes = keygen.nodes().to_vec(); // not secret: with them, this need not be done again
let (public, mut signer) = keygen.finish(0).unwrap(); // 0: no leaf is used yet

let signature = signer.sign(leaf, &message)?; // refuses a leaf that is used already
store(signer.next_leaf()); // before the signature leaves the machine
assert!(verify(&public, &message, &signature));

// after a restart:
let keygen = Keygen::new(&seed, 18, nodes).unwrap();
let mut signer = keygen.finish_registered(&public, stored_next_leaf).unwrap(); // refuses the nodes of another key
```

### Using keys safely

**Two messages signed at one leaf let anybody forge signatures.** `Signer` refuses a leaf that it knows is used, but
it only knows what you tell it:

- Store `next_leaf()` durably, synced to disk, before the signature leaves the machine, and give it back after a restart.
- Never go on from an old copy of it: a restored backup or a virtual machine's snapshot has a stale one.
- Use a key in one place at a time. Two running copies sign at the same leaves.
- One seed makes one key. Never use a seed again, neither with another number of leaves nor for leanVRF.
- `scheme::sign` and `sign_again_at_used_leaf` do not check whether the leaf is used.

What handles a secret needs 128 KiB of free stack, which it zeroes.

leanVRF works the same way, but its keys have no state:

```rust
use libxmss::vrf::{Key, Keygen, verify};

let mut keygen = Keygen::new(&vrf_seed, 0, u32::MAX, Vec::new()).unwrap(); // every slot
keygen.advance(usize::MAX, threads);
let mut key = keygen.finish().unwrap();
let (root, cache) = (key.root(), key.to_bytes()); // Key::from_bytes(&vrf_seed, &root, &cache) is fast

let proof = key.prove(slot).unwrap(); // its first 40 bytes are the secret
assert!(verify(&root, slot.into(), &proof));
```

## What is proven

The Rust code is translated to Lean with [Charon and Aeneas](https://github.com/AeneasVerif/aeneas),
as in [libssz](https://github.com/lambdaclass/libssz), and compared with the specification:

- key generation, signing and verification never panic, and return what the specification returns;
- signing the same message at the same leaf always gives the same signature;
- the result does not depend on the CPU or on what is cached;
- the same holds for leanVRF's keys, proofs and verification.

With more than one thread, the proofs assume that the 113 lines of thread code return what one thread would. That is
tested, not proven.

[docs/guarantees.md](docs/guarantees.md) has the exact list and its checks, and
[docs/trust.md](docs/trust.md) what must be trusted.

## Speed

Against the two other libraries that give the same keys and signatures,
[leanVM](https://github.com/leanEthereum/leanVM) (`521e2b2`) and
[eth-xmss-vrf](https://github.com/ethereum/eth-xmss-vrf) (`26b64d1`). One thread; in brackets, how many
times as long as libxmss each takes.

**Ryzen 7 9700X, AVX-512**

| | libxmss | leanVM | eth-xmss-vrf |
|---|---|---|---|
| Key generation, a leaf | **4.7 µs** | 8.4 µs (1.8x) | 20.6 µs (4.4x) |
| Signing, average of 64 | **1.5 ms** | 11.4 ms (7.5x) | 27.1 ms (18x) |
| Verification | **9.3 µs** | 11.9 µs (1.3x) | 24.0 µs (2.6x) |
| Verification, in batches of 64 | **2.5 µs** | 11.9 µs (4.7x) | 24.0 µs (9.5x) |

**Apple M3 Pro**

| | libxmss | leanVM | eth-xmss-vrf |
|---|---|---|---|
| Key generation, a leaf | **16.6 µs** | 20.1 µs (1.2x) | 30.8 µs (1.9x) |
| Signing, average of 64 | **5.0 ms** | 27.1 ms (5.5x) | 39.0 ms (7.9x) |
| Verification | **12.0 µs** | 14.2 µs (1.2x) | 18.9 µs (1.6x) |
| Verification, in batches of 64 | **8.6 µs** | 14.2 µs (1.7x) | 18.9 µs (2.2x) |

**Ryzen 5 3600, AVX2**

| | libxmss | leanVM | eth-xmss-vrf |
|---|---|---|---|
| Key generation, a leaf | **30.0 µs** | 40.6 µs (1.4x) | 59.4 µs (2.0x) |
| Signing, average of 64 | **8.8 ms** | 54.3 ms (6.1x) | 77.5 ms (8.8x) |
| Verification | **25.3 µs** | 26.4 µs (1.04x) | 39.1 µs (1.5x) |
| Verification, in batches of 64 | **15.2 µs** | 26.4 µs (1.7x) | 39.1 µs (2.6x) |

Signing is so much faster mostly because a `Signer` keeps the 1,024 leaves around the next one, which the
others hash again for each signature. The first signature in each 1,024 leaves hashes them too, which these times
leave out: about 5 ms more on the 9700X and 17 ms on the M3 Pro. The others have no verification in batches.

**leanVRF**

| | libxmss | leanVM | eth-xmss-vrf |
|---|---|---|---|
| *Ryzen 7 9700X, AVX-512* | | | |
| Key generation, a slot | **0.041 µs** | 0.152 µs (3.7x) | 0.165 µs (4.0x) |
| Proof | **93 µs** | 188 µs (2.0x) | 200 µs (2.2x) |
| Verification | **4.6 µs** | 7.1 µs (1.5x) | 11.8 µs (2.5x) |
| Verification, in batches of 64 | **0.59 µs** | 7.1 µs (12x) | 11.8 µs (20x) |
| *Apple M3 Pro* | | | |
| Key generation, a slot | **0.147 µs** | 0.384 µs (2.6x) | 0.228 µs (1.6x) |
| Proof | **185 µs** | 419 µs (2.3x) | 258 µs (1.4x) |
| Verification | **4.2 µs** | 10.1 µs (2.4x) | 9.5 µs (2.3x) |
| Verification, in batches of 64 | **2.1 µs** | 10.1 µs (4.7x) | 9.5 µs (4.5x) |
| *Ryzen 5 3600, AVX2* | | | |
| Key generation, a slot | **0.260 µs** | 0.591 µs (2.3x) | 0.497 µs (1.9x) |
| Proof | **341 µs** | 586 µs (1.7x) | 504 µs (1.5x) |
| Verification | **9.3 µs** | 13.0 µs (1.4x) | 20.3 µs (2.2x) |
| Verification, in batches of 64 | **3.6 µs** | 13.0 µs (3.6x) | 20.3 µs (5.6x) |

The proof is one of a key over 2^20 slots, near the slot of the proof before.

### A full key

What one validator needs under the specification of ethlambda's `orb-devnet-1`: a leanXMSS key of 2^32
leaves, and a VRF key of 2^32 slots. On the 9700X, **one thread each**:

| | libxmss | leanVM | eth-xmss-vrf |
|---|---|---|---|
| leanXMSS key | **5.6 h** | 10.0 h (1.8x) | 24.6 h (4.4x) |
| VRF key | **2.9 min** | 10.9 min (3.7x) | 11.8 min (4.0x) |

These times are computed from those of a leaf and of a slot, not from a full run.

**With more threads.** libxmss and eth-xmss-vrf can share one key among all threads: with the 11 of the
M3 Pro, a leaf takes 2.4 µs in libxmss and 4.6 µs in eth-xmss-vrf (1.9x). With the 16 of the 9700X, a full
leanXMSS key takes libxmss 47 minutes. leanVM makes a key with one thread, so there one key still takes
10.0 hours. A VRF slot takes 0.021 µs in libxmss and 0.035 µs in eth-xmss-vrf with those 11 threads. That is what waiting for one key costs, not how fast the code is: with many keys to make, leanVM
can make one on each core, and the table above is the fair comparison.

### Tools that make validator keys

libxmss is a library: it makes no mnemonics, keystores or deposits. These do. The times are for a full
leanXMSS key, as **their authors publish them, on other machines**, so they do not compare the code:

| Tool | Hashes with | Without a GPU | With a GPU |
|---|---|---|---|
| [eth2-val-tools](https://github.com/ethpandaops/eth2-val-tools) `pq-keys` | leanVM 0.25, or its own GPU code | 22 h, one core of an M5 Max | 10 min, RTX 3090; 17 min, M5 Max |
| [ethstaker-deposit-cli](https://github.com/ethstaker/ethstaker-deposit-cli), not released yet | eth-xmss-vrf 0.2.0, or its own GPU code | 4 h, all of a Ryzen 7 7700X | "minutes" |
| [eth-xmss-vrf](https://github.com/ethereum/eth-xmss-vrf) `xmss keygen`: raw keys only | itself | 7.7 h, all of a Core Ultra 7 155H | 4.5 min, RTX 5090; 86 min, Intel Arc |
| libxmss, for comparison | itself | 47 min, all of a Ryzen 7 9700X | none |

A good GPU is faster than libxmss, which uses none.

### How it was measured

With `tools/bench`, in December 2026. Each library is a program of its own, built with thin LTO and for each
CPU: in one program with the others, leanVM was slower. On x86-64, the middle of three runs on one core, on
machines 94% to 98% idle beside a running node (99% for eth-xmss-vrf on the 3600). On the M3 Pro, the middle of
seven runs in turns, beside light work. The better of a build for that very CPU and one for `x86-64-v3`
counts. For leanVRF, the better of two runs on x86-64 (94% and 99% idle), and the middle of three on the M3 Pro.
The time with 16 threads is from an idle 9700X, with the previous version of the code, which takes as
long for a leaf.

## Layout

| Path | Contents |
|---|---|
| `crates/xmss/` | The library |
| `verification/` | The Lean models, the proofs and the scripts that check them |
| `fuzz/`, `tools/` | Fuzzing, timing checks, and the comparison with leanVM |
| `docs/` | Guarantees, trust report and decisions |
| [ROADMAP.md](ROADMAP.md) | The plan: priorities, phases and open tasks |

## Development

```sh
cargo test                     # needs only Rust
make -C verification proofs       # checks the proofs; needs Lean, through elan
make -C verification extract      # regenerates the Lean models; needs Charon and Aeneas
make -C verification check-model  # fails if the committed model is stale; needs the same
make -C verification memory-checks # Miri, sanitizers and fuzzing; needs a nightly Rust and cargo-fuzz
```

The first `make proofs` needs `lake exe cache get` in `verification/lean`, to download Mathlib's
build. Charon and Aeneas come from the Aeneas release `nightly-2026.12.24-e70d34e`; pass their paths
as `CHARON=` and `AENEAS=`.

Contributors start at [AGENTS.md](AGENTS.md). Vulnerabilities: [SECURITY.md](.github/SECURITY.md).

## License

Dual-licensed under [MIT](./LICENSE-MIT) or [Apache-2.0](./LICENSE-APACHE), at your option.
`verification/scripts/recheck.lean` comes from Lean and is under Apache-2.0 only.
