# What must be trusted

The theorems are about a Lean model of the Rust, not about the machine code. This is everything
between the two, and what is done about each part. What the theorems say is in
[guarantees.md](guarantees.md).

## Taken as correct

| Part | What a mistake would do | What is done about it |
|---|---|---|
| The specification, v0.2 | The library would be equal to a wrong scheme | Pinned. Its vectors, its Python signer and leanVM agree with the Rust |
| The specification of leanVRF, in Lean, from [eth-xmss-vrf](https://github.com/ethereum/eth-xmss-vrf) | As above | Pinned. See [below](#the-specification-of-leanvrf) |
| Lean's kernel | A false theorem could pass | `make recheck` runs it again on the compiled proofs |
| Charon and Aeneas | The model would not be the Rust | Pinned. `make difftest` runs both on the same inputs |
| Aeneas's models of the standard library | As above | As above. We use slices, arrays, `Vec`, `Box` and integer operations |
| rustc and LLVM | The binary would not be the Rust | The tests run on the release build |
| Our models of vector instructions | A kernel could be wrong on a real CPU | `make instructions` compares each with the CPU; `make kraken-crosscheck` proves most of the x86-64 ones equal to Kraken's; the engines are compared with the scalar one. All of them ran on such CPUs |

## Written by hand

All of it is in `verification/{lean,x86_64}/Libxmss/Code/{TypesExternal,FunsExternal}.lean`, and in
`x86_64/Libxmss/Code/Lanes64.lean`. The rest of `Code/` is generated, and `make
check-model` fails if it is not what the Rust gives.

- **Vector types**: a vector is its 64-bit lanes, lowest first.
- **Vector instructions**: one definition for each intrinsic that a kernel uses, from Arm's and Intel's
  documentation. [Kraken](https://github.com/AeneasVerif/kraken) has a semantics of x86-64, written by
  others and tested against CPUs. Our models of the instructions that it has are proven equal to it. It
  does not have `vprolq`, nor the instructions that only move lanes (set, extract, cast).
- **`Engine::detect`** returns some engine. The theorems hold for each engine, so they assume nothing
  about which. That the CPU has its instructions is a matter of `dispatch.rs`, which is small.
- **`wipe`** returns zeros, and **`wipe_stack`** does nothing. No theorem depends on them.
- **`parallel::search`, `parallel::roots` and `parallel::vrf_nodes`** have no definition. See below.

## Assumed by a theorem

`ParallelSearch`, `ParallelRoots` and `Vrf.ParallelNodes` say that the three functions of `parallel.rs` return
what one thread would. They are hypotheses, written in the statements, and only for more than one thread: with one
thread nothing is assumed. The file has 113 lines, and the tests compare it with one thread, also where
the system starts none.

## The specification of leanVRF

The official one is the Python of consensus-specs (`specs/izar`). Ours is in Lean, by others: `LeanVrf.lean`,
`Shake.lean` and `Keccak.lean` of eth-xmss-vrf. Nothing else of that repository is used. What links the two:

- **Over all slots**, theorems: the Lean secrets, root and proofs are equal to the Python ones, which we wrote
  again in Lean by hand (`Proofs/Vrf/Official.lean`). Its SHAKE256 is proven to be the one of leanXMSS.
- **Over a range of slots**, tests. The official specification has no such trees: they are leanVM's, for test
  networks, with another root. `make vrf-vectors` compares leanVM, the Lean and the official functions, to
  which it adds leanVM's rule for the nodes above no slot of the range.
- An internal review, by an AI agent, read the three side by side. A later change of the official one goes unnoticed: the
  check pins a commit.

What it says, and one may not expect:

- Verification takes any 64-bit slot. The leaf commits to all of it and the path takes the lower 32 bits, so a
  slot past the tree is not refused as such.
- It gives an answer, without a meaning, for an empty range and for the proof of a slot out of the range.
- What a key stores is in no specification: the format is leanVM's.
- It does not claim that the outputs are unique or unpredictable.

## `unsafe`

The library denies it except in these places, none of which a theorem covers:

- `kernels/`: the vector intrinsics, which touch registers only. No kernel reads or writes memory
  through a pointer.
- `dispatch.rs`: calls to functions compiled for instructions that the CPU must have. Only `detect`
  and `available`, which ask the CPU, make such an engine.
- `wipe.rs`: the volatile writes that zero a secret, and the stack that an operation used.

`make memory-checks` looks for undefined behaviour and finds none. Miri runs the scalar, AVX2 and AVX-512 engines
on a small example, and the wiping. It lacks one of the Arm intrinsics, so for that engine there is
AddressSanitizer, which runs the tests on the computer's own engines and notices less. ThreadSanitizer runs the
tests that use threads.

## Out of scope

- **The scheme's security.** The specification of leanXMSS proves it, from assumptions about Keccak. The one
  of leanVRF does not.
- **Misuse of keys.** One seed must make one key. `Signer` refuses to use a leaf twice, but only the
  caller can store `next_leaf` before a signature leaves the machine, and keep one signer for a key.
- **Memory.** In the model there is always enough. The real program aborts without it.
- **Side channels.** See [guarantees.md](guarantees.md#side-channels).
