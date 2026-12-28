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

- **Done:** phases 1 to 5 ([results](#phase-gates)).
- **Now:** X-071, one signature with AVX2: leanVM is faster there. The rest of phase 6 needs this
  repository to be public.
- **X-068:** done on a local branch of `orb-devnet-1`: same keys, signatures and key files as leanVM, and
  its tests pass. It cannot be pushed while this repository is private. `pq-devnet-5` first needs leanVM
  0.26. A signer keeps 48 KiB for each key, which may be too much for thousands of validators.
- **After it:** phase 7, leanVRF. It does not need the repository to be public.
- **Waiting for the owner:** going public.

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
| 3. Scalar proofs | Rust equals the spec, for every input | G1 to G4 proven for the scalar code; X-060, X-061 and X-062 done, with no planted bug pending |
| 4. Kernels | AVX-512, AVX2 and NEON+SHA3 Keccak | Each kernel proven equal to scalar, each instruction model tested on a real CPU (X-063), X-064 done, each faster than leanVM's on the same machine |
| 5. Algorithms | Lane scheduling, warm subtree, nonce search, threads | G1 to G5 proven for the default build; benchmarks for each operation against leanVM |
| 6. Release | 0.1 | Fuzzing (X-066), planted bugs all caught (X-061), trust report (X-065), secret handling checked (X-050), ethlambda's PQ branches run it |
| 7. leanVRF | The VRF of leanVM, which validators reveal RANDAO with | X-069 and X-070 done: the same roots and proofs as leanVM, proven equal to a Lean specification, and faster than leanVM on the same machine |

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
- **Independent review of the engine's statements, 2026-12-24.** It found the theorems sound, and four
  faults around them, all fixed: `Keygen::finish` always started at leaf 0, so a restart could reuse
  leaves; an internal verifier accepted more claims than it has lanes; key generation went on from the
  nodes of another key; and several threads panicked where none can start.
- **Phase 3, 2026-12-24: passed.** G1 to G4 are proven, for the scalar code and the engine, in both
  models: 31 theorems, only the three standard axioms, and Lean's kernel accepts them a second time. The
  Rust, its model and the specification agree on 67 inputs. No planted bug is pending: the checks catch
  the 93 in the Rust, 52 in the models, and 22 in the instructions (10 against an Arm CPU, 12 against
  Kraken). Six of the 93 are in the x86-64 kernels and were tried without such a CPU: AVX2 under Rosetta,
  AVX-512 under Miri. The next phase is still the right one.
- **Phase 4, 2026-12-28: passed.** Each kernel is proven equal to the scalar one. The models of its
  instructions agree with an Apple M3 Pro, a Ryzen 5 3600 (AVX2) and a Ryzen 7 9700X (AVX-512), where the
  tests also pass. Miri finds no undefined behaviour, but cannot run the Arm kernel. On one thread, each
  is faster than leanVM on the same machine at key generation, signing and verification
  ([numbers](CHANGELOG.md)). Only the 9700X was idle: the others were 93% to 97% idle.
  **Corrected the same day:** the benchmark slowed leanVM down. Measured on its own, it verifies one signature
  faster than our AVX2 kernel (26.2 against 27.9 us on an idle Ryzen 5 3600). That criterion is open again,
  as X-071. All others still hold.
- **Phase 5, 2026-12-28: passed.** G1 to G5 are proven for the default build, except that threads are
  assumed to return what one does, and tested. Each operation is measured against leanVM. The next phase
  is still the right one.

## Tasks

IDs are never reused. A finished task moves to the changelog.

| ID | Task | Done when | Needs |
|---|---|---|---|
| X-068 | ethlambda's PQ branches run libxmss | Their tests pass, on a branch that anyone can build | X-051 |
| X-051 | Switch CI on when the repository goes public | All jobs pass on `main`; `main` is protected | |
| X-071 | Verify one signature with AVX2 faster than leanVM | On an idle Ryzen 5 3600, with `tools/bench`. Proven like the rest | |
| X-069 | Take on a specification of leanVRF | The Lean one of [eth-xmss-vrf](https://github.com/ethereum/eth-xmss-vrf/blob/master/formal/EthVRF/Spec/LeanVrf.lean), pinned. Compared on the same inputs with the Python of consensus-specs, which is the official one (`specs/izar`), and with leanVM's Rust. Reviewed independently, as it joins what is trusted | |
| X-070 | leanVRF in Rust | Same roots, proofs and caches as leanVM's `lean_vrf`. Proven equal to X-069 and never to panic. Key generation on several threads, that can stop and go on. Every operation measured against leanVM and eth-xmss-vrf on Arm, AVX2 and AVX-512 | X-069 |

## Not planned

- Assembly kernels. Aeneas cannot read them. Reconsider if one is more than 5% faster than our
  intrinsics.
- Aggregation, leanVM guests and proofs of the scheme's security. The spec proves its security.
