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
