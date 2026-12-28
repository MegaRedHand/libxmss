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

Against [leanVM](https://github.com/leanEthereum/leanVM) (`521e2b2`), which gives the same keys and
signatures. One thread, libxmss first:

| | Ryzen 7 9700X, AVX-512 | Apple M3 Pro | Ryzen 5 3600, AVX2 |
|---|---|---|---|
| Key generation, a leaf | **4.7 µs**, 12.2 µs (2.6x) | **16.0 µs**, 19.6 µs (1.2x) | **35.0 µs**, 49.6 µs (1.4x) |
| Signing, average of 64 | **1.5 ms**, 16.2 ms (11x) | **5.2 ms**, 26.0 ms (5x) | **10.1 ms**, 64.6 ms (6.4x) |
| Verification | **9.5 µs**, 14.1 µs (1.5x) | **12.0 µs**, 14.1 µs (1.2x) | **29.1 µs**, 33.0 µs (1.1x) |
| Verification, in batches of 64 | **2.6 µs**, 14.1 µs (5.4x) | **8.2 µs**, 14.1 µs (1.7x) | **17.8 µs**, 33.0 µs (1.9x) |

With every thread, libxmss makes a leaf in 0.66 µs and a signature in 0.31 ms on the 9700X (16 threads),
and in 2.9 µs and 0.86 ms on the M3 Pro (11). leanVM uses one thread for each key and signature.

### A full key

What one validator needs under the specification of ethlambda's `orb-devnet-1`: a leanXMSS key of 2^32
leaves, and a VRF key of 2^32 slots. On the 9700X:

| | libxmss, 16 threads | libxmss, 1 thread | leanVM |
|---|---|---|---|
| leanXMSS key | 47 min | 5.6 h | 14.6 h |
| VRF key, made by leanVM on one thread | 12.5 min | 12.5 min | 12.5 min |
| **Total** | **1.0 h (15x)** | **5.8 h (2.5x)** | **14.8 h** |

These times are computed from those of a leaf and of a slot, not from a full run. Testnets use smaller
keys: with 2^20 of each, the totals are 0.9 s, 5.1 s and 13 s.

### How it was measured

`cargo run --release --bin bench` in `tools/cross-check`, the middle of three to five runs, in December
2026. Both libraries choose their instructions at run time. The 9700X was idle for the first table, and
the other two were 93% to 96% idle. The numbers of the 9700X and the M3 Pro are from just before key
generation and signing began to zero their stack. That made no clear difference on the 9700X, and was not
measured on the M3 Pro.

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
