# libxmss roadmap

This is the only planning document: the goal, where we are, the phases and one row per open task.
It is an order, not a schedule. Decisions live in [docs/decisions.md](docs/decisions.md), the exact
guarantees in [docs/guarantees.md](docs/guarantees.md), finished work in
[CHANGELOG.md](CHANGELOG.md).

## Goal

The fastest leanXMSS we can build, for key generation, signing and verification, where every fast
path is proven in Lean to return exactly what the
[specification](https://github.com/ethereum/lean-xmss-specs) returns.

## Now, next

- **Done:** phases 1 and 2 (2026-12-24, [results](#phase-gates)).
- **Now:** phase 3: the proofs (X-010, X-020 to X-023) and the checks around them (X-060 to X-062,
  X-067).
- **Next:** phase 4.
- **Waiting for the owner:** nothing.

## Priorities

In this order. A lower one waits when it conflicts with a higher one.

1. **Soundness.** A false theorem, a wrong signature or a reused leaf outranks everything.
2. **Proof coverage.** No fast path is on by default before its proof lands.
3. **Speed.** Every kernel and algorithm change is measured.
4. **API and ergonomics.**

## Rules

1. **Done-when first.** Each task has a check that fails before the work and passes after it. For a
   proof, that is the theorem statement.
2. **Small commits, straight to `main`.** Each names its task ID, and leaves the tests and the
   proofs passing. This changes when the repository goes public.
3. **Every guarantee has something that fails if it breaks**: a theorem, a test or a planted bug,
   listed in [docs/guarantees.md](docs/guarantees.md).
4. **The model tracks the code.** A commit that changes proven Rust also regenerates the Aeneas
   model and updates the proof. CI is off while the repository is private, so whoever commits runs
   the checks and says which ones ran.
5. **No `sorry`, no new axiom.** Only `propext`, `Classical.choice` and `Quot.sound`.
6. **Speed claims need numbers**: before and after, the CPU, the command and an idle machine. An
   optimization that shows no gain is not merged.
7. **The spec is pinned.** Moving the pin is a task of its own, and lists what changed.
8. **The owner decides** scope, the public API, the trusted base and the spec pin. Agents bring
   options and a recommendation. Answers are recorded with their date.
9. **Reviewed independently.** Changes to proven statements, kernels or signing state get a review
   from someone who has not seen the author's conclusions.
10. **Phase gate.** At the end of each phase, check its exit criteria one by one, record the result
    here, and confirm that the next phase is still the right one before starting it.

## Phases

| Phase | Delivers | Exit criteria |
|---|---|---|
| 1. Feasibility | Scalar Keccak-f[1600] in Rust, extracted and proven | `keccak_f` equals the spec's `keccakF1600` for every state; `make proofs` checks the proof and its axioms. **If this fails, stop and rethink the approach.** |
| 2. Scalar scheme | `keygen`, `sign`, `verify`, in simple Rust | The spec's vectors pass; random keys, signatures and rejections match the spec's Python signer and leanVM |
| 3. Scalar proofs | Rust equals the spec, for every input | G1 to G4 proven for the scalar code; X-060, X-061 and X-062 done |
| 4. Kernels | AVX-512, AVX2 and NEON+SHA3 Keccak | Each kernel proven equal to scalar, each instruction model tested on a real CPU (X-063), X-064 done, each faster than leanVM's on the same machine |
| 5. Algorithms | Lane scheduling, warm subtree, nonce search, threads | G1 to G5 proven for the default build; benchmarks for each operation against leanVM |
| 6. Release | 0.1 | Fuzzing (X-066), planted bugs all caught (X-061), trust report (X-065), secret handling checked (X-050), ethlambda's PQ branches run it |

## Phase gates

- **Phase 1, 2026-12-24: passed.** `keccak_f.spec` proves the scalar permutation equal to the
  specification's for every state, with only the three standard axioms. Aeneas translated the Rust
  with no hand edits and no external models. A planted wrong rotation, a `sorry` and a stale model
  each made the checks fail. An independent review found
  the statements sound, and three gaps in the checks: X-061, X-062 and X-067.
- **Phase 2, 2026-12-24: passed.** The spec's vectors pass, signatures byte for byte. leanVM agrees
  on 45 random keys and signatures and on 9,000 verdicts, most on damaged signatures. The spec's
  Python signer agrees on 3 keys and signatures (`tools/cross-check`). The next phase is still the
  right one: the statements of phase 3 already type-check against the spec.

## Tasks

IDs are never reused. A finished task moves to the changelog.

| ID | Task | Done when | Needs |
|---|---|---|---|
| X-010 | Prove Keccak-256 and SHAKE256 over bytes | Equal to the spec for every input length, proven | |
| X-012 | Clean baseline of leanVM on an idle machine | Numbers for each operation, on Arm and on x86-64 | |
| X-020 | Prove `verify` | G1 and G2 for `verify` | X-010 |
| X-021 | Prove `keygen` | G1 and G2 for `keygen`, every `b` from 0 to 32 | X-010 |
| X-022 | Prove `sign` | G1, G2 and G3 for `sign` | X-010 |
| X-023 | Prove that signing is deterministic | G4 for the scalar signer | X-022 |
| X-060 | Differential test of the Lean model | The compiled Lean model, the spec and the Rust agree on the same inputs, valid and damaged. It tests Charon and Aeneas, which no theorem covers | |
| X-061 | `planted_bugs.py` | Plants bugs one at a time in the Rust, in the model and in the instruction models; fails if a test or a proof misses one, or fails without a bug | |
| X-062 | Tests of `check_axioms.py` | Lean outputs that it must accept and reject: `sorry`, a new axiom, a missing theorem. A changed or missing statement fails until its committed copy is updated, and so does `debug.skipKernelTC` | |
| X-063 | Instruction models against CPUs | Each model equals the real instruction on edge and random inputs; the x86 ones also proven equal to Kraken's semantics where Kraken has them | |
| X-064 | Memory and register checks of the kernels | Miri passes; tests at every alignment; every instruction set tested, emulated if needed; vectors stay in registers | |
| X-067 | The proven code is the shipped code | The model is extracted in release for every shipped configuration; a check rejects any `cfg` that is not on a reviewed list; tests also run in release | |
| X-065 | Trust report | Lists every hand-written model, rewrite and assumption, and what is out of scope | X-020, X-021, X-022 |
| X-066 | Fuzzing | `verify` on arbitrary bytes, and the kernels against scalar, run clean | |
| X-030 | NEON+SHA3 kernel | Phase 4 exit criteria | X-012 |
| X-031 | AVX-512 kernel | Phase 4 exit criteria | X-012 |
| X-032 | AVX2 kernel | Phase 4 exit criteria | X-012 |
| X-040 | Warm subtree: keep the 1,024-leaf block between signatures | G4 holds for any cache state; signing the next leaf does not rebuild the block | X-023 |
| X-041 | Nonce search: fixed lanes, partial last round, popcount | Still returns the least nonce, proven | X-023, X-030 |
| X-042 | Verify: schedule the 80 chains over the lanes; batch across signatures | Equal to scalar `verify`, proven | X-020, X-030 |
| X-043 | Threads for `keygen` and the nonce search | Any split merges to the same result, proven; the thread code is small and reviewed | X-021, X-041 |
| X-044 | Resumable `keygen` | A run stopped and resumed at any point gives the same key | X-043 |
| X-051 | Switch CI on when the repository goes public | All jobs pass on `main`; `main` is protected | |
| X-050 | Leaf-reuse and secret handling in the API | Reuse needs an explicit, named call; secrets are wiped; timing checked | X-040 |

## Not planned

- Assembly kernels. Aeneas cannot read them. Reconsider if one is more than 5% faster than our
  intrinsics.
- Aggregation, leanVM guests and proofs of the scheme's security. The spec proves its security.
