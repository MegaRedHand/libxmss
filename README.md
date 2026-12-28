# libxmss

[leanXMSS](https://github.com/ethereum/lean-xmss-specs) signatures in Rust, built to be as fast as
possible and proven in Lean to return exactly what the specification returns.

> [!WARNING]
> Early development. Every operation is proven equal to the specification for every input, but nobody
> outside the project has reviewed it, and the leanXMSS scheme itself is still being audited. Do not
> use this.

leanXMSS is the hash-based, post-quantum signature scheme planned for Ethereum's consensus layer.
Its keys are **stateful**: each of a key's leaves may sign only one message, ever.

## Use

```rust
use libxmss::signer::{Keygen, verify};

let mut keygen = Keygen::new(&seed, 18, Vec::new()).unwrap(); // 2^18 leaves
keygen.advance(usize::MAX, threads);
let nodes = keygen.nodes().to_vec(); // not secret: with them, this need not be done again
let (public, mut signer) = keygen.finish(0).unwrap(); // after a restart: finish(stored)

let signature = signer.sign(leaf, &message)?; // refuses a leaf that is used already
store(signer.next_leaf()); // before the signature leaves the machine
assert!(verify(&public, &message, &signature));
```

## What is proven

The Rust code is translated to Lean with [Charon and Aeneas](https://github.com/AeneasVerif/aeneas),
as in [libssz](https://github.com/lambdaclass/libssz), and compared with the specification:

- key generation, signing and verification never panic, and return what the specification returns;
- signing the same message at the same leaf always gives the same signature;
- the result does not depend on the CPU, the number of threads or what is cached.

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
| Key generation, a leaf | **4.7 µs** | 8.5 µs (1.8x) | 20.6 µs (4.4x) |
| Signing, average of 64 | **1.5 ms** | 11.4 ms (7.6x) | 27.1 ms (18x) |
| Verification | **9.5 µs** | 11.9 µs (1.3x) | 24.0 µs (2.5x) |
| Verification, in batches of 64 | **2.6 µs** | 11.9 µs (4.6x) | 24.0 µs (9.2x) |

**Apple M3 Pro**

| | libxmss | leanVM | eth-xmss-vrf |
|---|---|---|---|
| Key generation, a leaf | **18.1 µs** | 20.4 µs (1.1x) | 32.6 µs (1.8x) |
| Signing, average of 64 | **5.1 ms** | 28.3 ms (5.5x) | 41.6 ms (8.1x) |
| Verification | **12.6 µs** | 14.3 µs (1.1x) | 19.8 µs (1.6x) |
| Verification, in batches of 64 | **8.9 µs** | 14.3 µs (1.6x) | 19.8 µs (2.2x) |

**Ryzen 5 3600, AVX2** (provisional: the machine was busy)

| | libxmss | leanVM | eth-xmss-vrf |
|---|---|---|---|
| Key generation, a leaf | **35.1 µs** | 40.3 µs (1.1x) | 61.7 µs (1.8x) |
| Signing, average of 64 | **10.8 ms** | 55.1 ms (5.1x) | 80.6 ms (7.5x) |
| Verification | 28.3 µs | **26.6 µs** (0.9x) | 40.1 µs (1.4x) |
| Verification, in batches of 64 | **17.8 µs** | 26.6 µs (1.5x) | 40.1 µs (2.3x) |

Signing is so much faster mostly because a `Signer` keeps the 1,024 leaves around the next one, which the
others hash again for each signature. The others have no verification in batches.

With all 11 threads of the M3 Pro, a leaf takes 2.8 µs, and 6.7 µs in eth-xmss-vrf. leanVM makes a key
with one thread.

### A full key

What one validator needs under the specification of ethlambda's `orb-devnet-1`: a leanXMSS key of 2^32
leaves, and a VRF key of 2^32 slots. On the 9700X:

| | libxmss, 16 threads | libxmss, 1 thread | leanVM, 1 thread | eth-xmss-vrf, 1 thread |
|---|---|---|---|---|
| leanXMSS key | 47 min | 5.6 h | 10.1 h | 24.6 h |
| VRF key, 1 thread | 11 min (leanVM's) | 11 min (leanVM's) | 11 min | 12 min |
| **Total** | **1.0 h** | **5.8 h** | **10.3 h** | **24.8 h** |

These times are computed from those of a leaf and of a slot, not from a full run. eth-xmss-vrf can use every
thread too, for both keys, which was not measured on this machine.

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
CPU: in one program with the others, leanVM was slower. On the 9700X and the 3600, on one core beside a running
node: the middle of three runs on the 9700X, 98% idle, and the best of six on the 3600, 3% to 55% idle. On the
M3 Pro, the best of six runs beside other work. The better of a build for that very CPU and one for
`x86-64-v3` counts. The time with 16 threads is from an idle 9700X, before key generation began to zero its
stack.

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
```

The first `make proofs` needs `lake exe cache get` in `verification/lean`, to download Mathlib's
build. Charon and Aeneas come from the Aeneas release `nightly-2026.12.24-e70d34e`; pass their paths
as `CHARON=` and `AENEAS=`.

Contributors start at [AGENTS.md](AGENTS.md).

## License

Dual-licensed under [MIT](./LICENSE-MIT) or [Apache-2.0](./LICENSE-APACHE), at your option.
