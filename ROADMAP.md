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

- **Now:** phase 1, the open tasks X-001 to X-005.
- **Next:** phase 2.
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
| 3. Scalar proofs | Rust equals the spec, for every input | G1 to G4 proven for the scalar code |
| 4. Kernels | AVX-512, AVX2 and NEON+SHA3 Keccak | Each kernel proven equal to scalar, each instruction model tested on a real CPU, each faster than leanVM's on the same machine |
| 5. Algorithms | Lane scheduling, warm subtree, nonce search, threads | G1 to G5 proven for the default build; benchmarks for each operation against leanVM |
| 6. Release | 0.1 | Fuzzing, planted bugs all caught, trust report, secret handling checked, ethlambda's PQ branches run it |

## Tasks

IDs are never reused. A finished task moves to the changelog.

| ID | Task | Done when | Needs |
|---|---|---|---|
| X-001 | Pin the toolchain: Lean, Aeneas, Charon, spec, Mathlib | One Lake project imports both Aeneas and the spec, and builds from a clean checkout | |
| X-003 | Extract it with Aeneas | The model builds in Lean with no hand edits | X-001 |
| X-004 | Prove `keccak_f` equals the spec | The theorem holds for every state, with only the three standard axioms | X-003 |
| X-005 | Show that the checks catch mistakes | They fail on a planted `sorry`, on a stale model and on a planted wrong rotation | X-004 |
| X-010 | Keccak-256 and SHAKE256 over bytes | Equal to the spec for every input length, proven | X-004 |
| X-011 | Scalar `verify`, `keygen`, `sign` | Phase 2 exit criteria | X-010 |
| X-012 | Clean baseline of leanVM on an idle machine | Numbers for each operation, on Arm and on x86-64 | |
| X-020 | Prove `verify` | G1 and G2 for `verify` | X-011 |
| X-021 | Prove `keygen` | G1 and G2 for `keygen`, every `b` from 0 to 32 | X-011 |
| X-022 | Prove `sign` | G1, G2 and G3 for `sign` | X-011 |
| X-023 | Prove that signing is deterministic | G4 for the scalar signer | X-022 |
| X-030 | NEON+SHA3 kernel | Phase 4 exit criteria | X-004, X-012 |
| X-031 | AVX-512 kernel | Phase 4 exit criteria | X-004, X-012 |
| X-032 | AVX2 kernel | Phase 4 exit criteria | X-004, X-012 |
| X-040 | Warm subtree: keep the 1,024-leaf block between signatures | G4 holds for any cache state; signing the next leaf does not rebuild the block | X-023 |
| X-041 | Nonce search: fixed lanes, partial last round, popcount | Still returns the least nonce, proven | X-023, X-030 |
| X-042 | Verify: schedule the 80 chains over the lanes; batch across signatures | Equal to scalar `verify`, proven | X-020, X-030 |
| X-043 | Threads for `keygen` and the nonce search | Any split merges to the same result, proven; the thread code is small and reviewed | X-021, X-041 |
| X-044 | Resumable `keygen` | A run stopped and resumed at any point gives the same key | X-043 |
| X-051 | Switch CI on when the repository goes public | All jobs pass on `main`; `main` is protected | X-005 |
| X-050 | Leaf-reuse and secret handling in the API | Reuse needs an explicit, named call; secrets are wiped; timing checked | X-040 |

## Not planned

- Assembly kernels. Aeneas cannot read them. Reconsider if one is more than 5% faster than our
  intrinsics.
- Aggregation, leanVM guests and proofs of the scheme's security. The spec proves its security.
