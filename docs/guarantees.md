# Guarantees

What libxmss promises, and what fails if a promise breaks. `keygen`, `sign` and `verify` of the
spec are read with its permutation set to its own `keccakF1600`.

| ID | Guarantee | Checked by | Status |
|---|---|---|---|
| G1 | **No panic.** Every operation returns, on every input. | theorem | scalar code: proven |
| G2 | **Same outputs as the spec.** For every input, Rust and the spec return the same bytes, or both refuse. | theorem | scalar code: proven |
| G3 | **Least nonce.** `sign` uses the first nonce the spec accepts. | theorem, part of G2 | scalar code: proven |
| G4 | **Deterministic signing.** For one key, the same message and leaf always give the same signature, however many times and in whatever order `sign` is called. | theorem | scalar code: proven |
| G5 | **One answer everywhere.** The output does not depend on the kernel, the lane count, the number of threads or what is cached. | theorem; the thread code is tested | open |

What is proven is the scalar code, in `verification/lean/Libxmss/Proofs/`:

- `keygen.spec`: for every seed and `b`, the specification's keys if `b <= 32`, and `None` above.
- `sign.spec`: for a key that `keygen` made, every leaf index and every message.
- `verify.spec`: for byte strings of any length.
- `signAll.spec` and `signAll.deterministic`: G4, for any sequence of requests.

## Deterministic signing (G4)

A Rust function without state is deterministic once translated to Lean, so for the scalar signer G4
follows from G2. It says more once the signer keeps state (X-040). The statement is therefore about
any sequence of calls: whatever was signed before, and whatever the cache holds, `sign` returns
`Spec.sign key leaf message`. Two calls with the same inputs then return the same bytes.

This makes signing the *same* message twice at a leaf safe. Signing two *different* messages at one
leaf is never safe, and no theorem here prevents it: see X-050.

## Not guaranteed by a proof

- **Trusted:** Lean's kernel, Charon, Aeneas and its models of the standard library, rustc, our
  models of SIMD instructions (tested against CPUs), and the specification.
- **Memory:** Aeneas's model of `Vec` never runs out of memory. The real one aborts.
- **Threads:** Aeneas does not model them. The merge is proven, the thread code is not.
- **Side channels:** constant time and wiping secrets are tested, not proven.
