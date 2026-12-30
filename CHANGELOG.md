# Changelog

## Unreleased

- Ready to go public: [a security policy](.github/SECURITY.md), and a CI workflow split into jobs that can finish. It is
  still off, and has never run.
- `make memory-checks`: Miri, AddressSanitizer, ThreadSanitizer and a minute of each fuzz target, with a new one for
  leanVRF. They find nothing, and each finds a bug planted for it. Miri now also runs the wiping, which its example
  never did.
- `Keygen.advance.any`: `advance` returns also from wrong nodes, which G1 claimed and no theorem said. An internal
  review found it, and that the README claimed too much about threads and said too little about using keys safely.
- `Refused` is an `Error`.
- `Keygen::finish_registered(public, next_leaf)` gives a signer only if the stored nodes make the registered public
  key. leanVM and eth-xmss-vrf refuse other nodes when they load a key; here the caller had to compare. Four new
  theorems: from right nodes it gives the specification's key or none, and from wrong ones it returns, with the
  registered key or none. The stack test found that
  a first version left the seed on the stack in a build without LTO.
- Compared with leanVM (`521e2b2`) and eth-xmss-vrf (`26b64d1`): that was the one check of theirs that we lacked. One
  assurance of theirs we still lack: outside of their Rust crates, they verify with assembly that has proofs in Lean,
  which needs no trust in a compiler. Our proofs also cover keys and signing, but [trust rustc](docs/trust.md).
- X-072: when key generation hashes two chains in turn, NEON and AVX-512 use the Keccak round from before X-071,
  which has fewer operations but needs more registers. A leaf on an M3 Pro, the median of 40 runs each: 16.90 to
  16.55 us. It was 16.42 before X-071, so 0.8% of the 2.9% lost remains. The hashes that wait for each other keep
  the new round: with the old one, verification and leanVRF were slower. With AVX-512: 4.74 to 4.71 us. Nothing else
  changed.
- X-070: leanVRF, as the module `vrf`: `Keygen`, which can stop, go on and use several threads, `Key`, `verify` and
  `verify_batch`, with every kernel. Proven equal to the specification of X-069, and never to panic, also from
  wrong nodes or a wrong cache. Key generation hashes as many batches of 1,024 secrets at once as the kernel has
  lanes, and keeps only the nodes that wait for their sibling. The [README](README.md#speed) has the times:
  1.4 to 3.7 times as fast as leanVM. Reviewed internally, tested with AVX2 and AVX-512 on real CPUs, and Miri
  finds nothing.
- The planted bugs for leanVRF found one gap in the tests: nothing tried a proof that is too long.
- Each thread zeroes its stack in one place, `on_threads`.
- `make difftest` runs six Lean processes, for 87 inputs in 2.5 minutes.
- X-069: a specification of leanVRF in Lean, the one of eth-xmss-vrf at `26b64d1`. Its secrets, root and proofs
  over all slots are proven equal to the official Python (consensus-specs `94a7e43`), written again in Lean.
  leanVM, the official Python and the Lean agree on 13 keys, 37 proofs and 99 verdicts (`make vrf-vectors`).
  Reviewed internally.
- X-071: the Keccak round of the engine works on one row at a time and goes back and forth between two states,
  which needs fewer registers. The AVX2 kernel also asks for BMI1 and BMI2; without them, a CPU gets the scalar
  one. Before and after, one thread:

  | | Ryzen 5 3600, AVX2 | Ryzen 7 9700X, AVX-512 | M3 Pro |
  |---|---|---|---|
  | Key generation, a leaf | 34.4 to 29.8 us | 4.73 to 4.77 us | 16.6 to 17.0 us |
  | Verification | 28.2 to 25.3 us | 9.47 to 9.27 us | 12.6 to 11.9 us |
  | Verification, in batches of 64 | 17.5 to 15.2 us | 2.61 to 2.54 us | 8.9 to 8.5 us |

  One signature with AVX2 now takes less than in leanVM (26.4 us). In a build without `-Ctarget-cpu` it took
  31.4 us, and takes 25.6. Key generation on Arm lost 2%: X-072.
- X-064: Miri again finds nothing in the scalar, AVX2 and AVX-512 engines (`cargo miri run --example engines`
  with `-Ctarget-feature=+avx2,+bmi1,+bmi2`, or those and `+avx512f,+avx512vl,+avx512dq`: without BMI it would
  skip AVX2).
- X-012: `tools/bench` replaces `bench` in `tools/cross-check`. It builds each library as a program of its own,
  and adds eth-xmss-vrf. **The times of leanVM further down are too high:** in one program with libxmss, built
  with fat LTO, it was slower than on its own. On its own on the 9700X it takes 8.5 us for a leaf, 11.4 ms to
  sign and 11.9 us to verify, not 12.2, 16.2 and 14.1. The [README](README.md#speed) has the new numbers.
- X-050: key generation and signing zero the stack they used, where parts of the seed stayed before
  ([limits](docs/guarantees.md#side-channels)). They need at least 128 KiB of free stack.
- `Keygen::new` tells to compare the public key with the registered one when a key is made from stored nodes:
  a changed node makes another public key, and signing under both lets others forge signatures.
- X-012, X-031, X-032: libxmss and leanVM on x86-64, one thread, both built for `x86-64-v3` and choosing
  their instructions at run time (`RAYON_NUM_THREADS=1 taskset -c N bench`). With AVX-512: a Ryzen 7 9700X,
  idle, the middle of five runs. With AVX2: a Ryzen 5 3600, the other cores 94% to 95% idle, the middle of
  seven. On that one leanVM's key generation took about 49.6 us in all
  other runs, which the README uses.

  | | libxmss, AVX-512 | leanVM | libxmss, AVX2 | leanVM |
  |---|---|---|---|---|
  | Key generation, a leaf | 4.71 us | 12.2 us | 35.1 us | 54.9 us |
  | Signing, average of 64 | 1.51 ms | 16.2 ms | 10.1 ms | 70.2 ms |
  | Verification | 9.46 us | 14.1 us | 29.1 us | 33.0 us |
  | Verification, in batches of 64 | 2.59 us | 14.1 us | 17.9 us | 33.0 us |

  With 16 threads, the 9700X takes 0.66 us for a leaf and 0.31 ms to sign.
- X-063: on the 9700X, the models of all 22 x86-64 instructions agree with the CPU on 73,216 runs, the tests
  pass, and leanVM agrees on 20 keys and signatures and 4,000 verdicts.
- X-030: key generation advances two chains in turn, so that no hash waits for the one before it: 20.4 to
  16.0 us a leaf on an M3 Pro. Before, leanVM took 19.8 us in the same run. With AVX2 it is 1% to 2% slower.
- X-012, X-030: libxmss and leanVM on an M3 Pro, the middle of three runs with the CPU 93% to 95% idle
  (`bench` in `tools/cross-check`, with `RAYON_NUM_THREADS=1` for one thread). leanVM used one thread in both.

  | | libxmss, 1 thread | libxmss, 11 threads | leanVM |
  |---|---|---|---|
  | Key generation, a leaf | 16.0 us | 2.89 us | 19.6 us |
  | Signing, average of 64 | 5.19 ms | 0.86 ms | 26.0 ms |
  | Verification | 12.0 us | | 14.1 us |
  | Verification, in batches of 64 | 8.2 us | | 14.1 us |
- X-032: with AVX2, a signature on its own is verified with one-lane code where the hashes depend on each
  other: 37.1 to 29.3 us on a Ryzen 5 3600. Before, it was slower than leanVM.
- X-063: the models of the AVX2 kernel's instructions agree with that CPU on 41,472 runs, and the tests pass
  on it.
- X-066: an hour of fuzzing for each target, on Arm, finds nothing: 384,050 runs of `verify` and `verify_batch`
  on every engine against the scalar one, and 16,054 sequences of calls to a signer.
- X-064: Miri finds no undefined behaviour in the scalar, AVX2 and AVX-512 engines; it cannot run the Arm
  one. A round of Keccak keeps its state in registers on Arm and with AVX-512, but for 1 to 4 vectors.
  AVX2 cannot: it has 16 registers for 25 lanes.
- X-050: only `sign_again_at_used_leaf` signs at a used leaf index. Secrets are wiped on drop. Valgrind
  finds no branch or address that depends on the seed, in the scalar engine.
- X-060, X-061: the checks cover the fast engine. Every planted bug is caught, none is pending, and
  `make planted-bugs` also changes the models of the instructions. `make difftest` runs the fast API.
- `make proofs` and `make recheck` check the x86-64 project too.
- X-065: [docs/trust.md](docs/trust.md) lists all that is trusted, assumed or out of scope.
- X-044: `signer::Keygen` stops and goes on, with the same key; `Keygen.restart` proves that a signer
  made again from what was stored never reuses a leaf.
- X-043: threads for key generation and the nonce search. They are assumed, in the statements, to return
  what one thread does.
- X-040, X-041, X-042: `signer`, the fast API: a block of 1,024 leaves kept between signatures, and the
  nonce search and verification spread over vector lanes. Proven equal to the specification.
- X-023: signing proven deterministic, for any sequence of requests.
- X-020, X-021, X-022: `verify`, `keygen` and `sign` proven equal to the specification for every input,
  and never to panic.
- X-010: Keccak-256 and SHAKE256 proven equal to the specification, for every length.
- X-061: `make planted-bugs` plants bugs in the Rust and in its model. The tests catch every one,
  after a new test of the randomizer's increment.
- X-060: `make difftest` runs the Rust, its Lean model and the specification on the same inputs.
- X-062: `make proofs` fails if a main theorem's statement is not the committed one, or on `sorry`,
  `debug.skipKernelTC` and other ways around the kernel. `make recheck` runs the kernel again.
- X-067: the model is extracted from the release build, with overflow checks on. `make check-model`
  rejects code that depends on its configuration.
- X-011: `keygen`, `sign` and `verify` in scalar Rust. They match the specification's vectors, leanVM
  and the specification's Python signer.
- X-005: the checks catch a planted wrong rotation, a `sorry` and a stale model.
- X-004: `keccak_f` proven equal to the specification's Keccak-f[1600], for every state.
- X-003: the Lean model of `keccak_f`, generated by Aeneas with no hand edits.
- X-001: Lean 4.36.0, Aeneas, the specification v0.2 and Mathlib pinned in one project.
- X-002: scalar Keccak-f[1600], checked against the published vectors.
