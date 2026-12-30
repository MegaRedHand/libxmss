# Guarantees

What libxmss promises, and what fails if a promise breaks. `keygen`, `sign` and `verify` of the
spec are read with its permutation set to its own `keccakF1600`. For `vrf`, "the spec" is the Lean
specification of leanVRF ([what it is](trust.md#the-specification-of-leanvrf)).

| ID | Guarantee | Checked by |
|---|---|---|
| G1 | **No panic.** Every operation returns, on every input. | theorem, with one thread |
| G2 | **Same outputs as the spec.** For every input, Rust and the spec return the same bytes, or both refuse. | theorem |
| G3 | **Least nonce.** `sign` uses the first nonce the spec accepts. | theorem, part of G2 |
| G4 | **Deterministic signing.** For one key, the same message and leaf always give the same signature, however many times and in whatever order `sign` is called. | theorem |
| G5 | **One answer everywhere.** The output does not depend on the kernel, the lane count, the number of threads or what is cached. | theorem; the thread code is tested |
| G6 | **One signature for each leaf.** `Signer::sign` never signs at a leaf that signed before, also after a restart, if the last `next_leaf` was stored. | theorem |

With more than one thread, G1 to G6 assume that the thread code returns what one thread would. That is
[113 lines](trust.md#assumed-by-a-theorem), which are tested.

They hold for the simple code (`scheme`) and for the fast one (`signer`, `vrf`) with every kernel: scalar,
NEON with SHA3, AVX2 and AVX-512. The theorems are in `verification/lean/Libxmss/Proofs/`:

| Rust | Theorems |
|---|---|
| `scheme::{keygen, sign, verify}` | `keygen.spec`, `sign.spec`, `verify.spec`, `signAll.spec`, `signAll.deterministic` |
| `signer::verify`, `verify_batch` | `signer.verify.spec`, `signer.verify_batch.spec` |
| `signer::Keygen` | `Keygen.start.spec`, `new.spec`, `resume.spec`, `advance.spec`, `finish.spec`: stopped and resumed anywhere, it makes the specification's key. `Keygen.restart`: a key made again from its stored nodes and `next_leaf` goes on signing, with G6 over both runs |
| `signer::Keygen::finish_registered` | `Keygen.finish_registered.spec`: the signer of the specification's key, if all its nodes are there and the public key is its own, and none otherwise. `finish_registered.any`: from any nodes that `Keygen::new` took, also wrong ones, it returns, and a signer that it gives has the registered public key. `Keygen.advance.any`, `finish.any`: `advance` and `finish` return too |
| `signer::Signer` | `signerAll.spec`: any sequence of calls gives the specification's signatures. `signerAll.once` and `restart`: G6. `signerAll.deterministic`: G4. `signerAll.correct`: `signer::verify` accepts them all |
| `vrf::verify`, `verify_batch` | `Vrf.verify.spec`, `Vrf.verify_batch.spec`: for any bytes and every 64-bit slot |
| `vrf::Keygen` | `Vrf.Keygen.makes_key`: from any seed and range of slots, any steps that make all the nodes, on any numbers of threads and with a restart after any of them, give the key |
| `vrf::Key` | `Vrf.Key.root_spec`: its root is the specification's. `Vrf.keyAll.spec`: in any sequence of `prove`, `prepare` and of writing and reading the cache, each proof is the specification's, and only the slots outside of the range have none. `Vrf.Key.prove.verifies`: `verify` accepts them |
| `vrf::Key::from_bytes` | `Vrf.Key.from_bytes.spec`: takes any bytes; gives back the key whose cache it reads; any key that it gives has the root it was given, and valid proofs of its first and last slot |
| The same, after `vrf::Keygen::new` took wrong nodes | `Vrf.Keygen.new.ok`, `advance.any`, `finish.any`, `Vrf.Key.root.spec`, `prove.any`, `prepare.spec`, `to_bytes.any`: every call returns. The root is then another one, unless there is a collision |

## Stored nodes that are wrong

`Keygen::finish_registered` compares the public key, and so the root of the nodes. No theorem says that its signatures
then verify: nodes other than the key's under the same root are a collision of Keccak-256. With such nodes a
signature is wrong, but `verify` refuses it.

## A cache of leanVRF from somebody else

`Key::from_bytes` compares the root and verifies the proofs of the first and the last slot. No theorem says that
the other proofs are right: nodes other than the key's under the same root are a collision of SHAKE256. With such
nodes a proof is wrong, but `verify` refuses it.

## Deterministic signing (G4)

A Rust function without state is deterministic once translated to Lean, so for `scheme::sign` G4
follows from G2. It says more of `Signer`, which keeps state. The statement is therefore about any
sequence of calls: whatever was signed before, and whatever the cache holds, a signature is
`Spec.sign key leaf message`. Two calls with the same inputs then return the same bytes.

This makes signing the *same* message twice at a leaf safe, which
`Signer::sign_again_at_used_leaf` does. Signing two *different* messages at one leaf is never safe:
`Signer::sign` refuses it (G6), and `sign_again_at_used_leaf` and `scheme::sign` do not.

## The proofs are about the shipped code

- The model is the release build's plus overflow checks. Its proofs show that nothing overflows, so
  the shipped build, which has no such checks, computes the same. `make check-model` fails if the
  committed model is another one.
- `make check-model` also rejects `cfg`, `include!`, `env!` and build scripts outside a reviewed list
  (`verification/scripts/check_cfg.py`), so no other configuration compiles to other code.

## The theorems say what they said when reviewed

- `verification/lean/Statements.txt` has the statement of every main theorem, and our definitions
  that it needs. `make proofs` fails if Lean prints anything else. `make statements` rewrites the
  file, and its diff is what a reviewer reads.
- `make proofs` rejects axioms other than Lean's three, and `sorry`, `native_decide`,
  `debug.skipKernelTC` and the like anywhere in `Libxmss/`. `make recheck` runs the kernel again on
  the compiled modules, for a declaration added behind its back.
- All of this runs twice, for the Arm model and for the x86-64 one, with the same list of theorems and
  the same statements.

## The model does what the Rust does

- No theorem covers Charon and Aeneas. `make difftest` runs the compiled Rust, the model and the
  specification on the same Keccak states, messages, keys, signatures and VRF proofs, valid and damaged,
  and the three must agree. Lean interprets the model and the specification. One key, signature and
  verification go through the fast API, and three VRF keys, on the scalar kernel and on the Arm one.

## The checks notice a bug

- `make planted-bugs` plants one bug at a time in the Rust, where a test must fail; in the models,
  where the proof about the changed function must; and in the models of the instructions, which must
  then differ from the CPU. A CPU only tries the kernels and the instructions that it has.

## Side channels

Tested, not proven.

- **Timing:** `tools/constant-time` runs the code that handles the seed under Valgrind, which reports
  each branch and address that depends on it, and finds none. It checks the scalar engine on Arm.
- **The nonce search** is not constant time, by design: its time tells how many nonces it tried, and
  from the nonce in the signature that gives the first one. That is one output of a keyed hash, for that
  message only.
- **Wiping:** the seed and the nonce key are zeroed when a key, a signer or a key generation is
  dropped. Key generation and signing zero the stack they used before they return, also on the threads
  that make a key. In a release build, `tests/stack.rs` looks there for the seed, the nonce key and the
  start of the chains, and for the first secrets of a VRF key, on the calling thread. It does not look for
  what they can be computed from, such as the state of a hash. Copies can stay in registers, and where a key
  was before it moved, as into `Signer::new`.

## Not guaranteed by a proof

[trust.md](trust.md) lists what is trusted, assumed or out of scope.
