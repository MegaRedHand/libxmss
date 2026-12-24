# libxmss

[leanXMSS](https://github.com/ethereum/lean-xmss-specs) signatures in Rust, built to be as fast as
possible and proven in Lean to return exactly what the specification returns.

> [!WARNING]
> Early development. Only the Keccak permutation exists, and nothing is proven yet. The leanXMSS
> scheme itself is still being audited. Do not use this.

leanXMSS is the hash-based, post-quantum signature scheme planned for Ethereum's consensus layer.
Its keys are **stateful**: each of a key's leaves may sign only one message, ever.

## What will be proven

The Rust code is translated to Lean with [Charon and Aeneas](https://github.com/AeneasVerif/aeneas),
as in [libssz](https://github.com/lambdaclass/libssz), and compared with the specification:

- key generation, signing and verification never panic, and return what the specification returns;
- signing the same message at the same leaf always gives the same signature;
- the result does not depend on the CPU, the number of threads or what is cached.

[docs/guarantees.md](docs/guarantees.md) has the exact list, its status and what must be trusted.

## Layout

| Path | Contents |
|---|---|
| `crates/xmss/` | The library |
| `verification/` | The Lean model, the proofs and the script that checks their axioms |
| `docs/` | Guarantees and decisions |
| [ROADMAP.md](ROADMAP.md) | The plan: priorities, phases and open tasks |

## Development

```sh
cargo test                     # needs only Rust
make -C verification extract   # regenerates the Lean model; needs Charon and Aeneas
make -C verification proofs    # checks the proofs; needs Lean, through elan
```

Contributors start at [AGENTS.md](AGENTS.md).

## License

Dual-licensed under [MIT](./LICENSE-MIT) or [Apache-2.0](./LICENSE-APACHE), at your option.
