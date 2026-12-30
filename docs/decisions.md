# Decisions

Newest first. An answer counts when the owner gave it; its date is here.

## 2026-12-30

- **Still private**, with CI off, until the owner says otherwise.
- **Memory checks** with Miri, AddressSanitizer and ThreadSanitizer, and a fuzz target for leanVRF.
- **Vulnerabilities** are reported as for ethlambda and ethrex.

Default chosen by the agent, open to veto:

- **The longest CI jobs** (planted bugs, the second check by Lean's kernel, comparing with the Lean model) run on
  `main` and on request, not on pull requests.

## 2026-12-28

- **leanVRF** joins the roadmap, as phase 7: a validator needs a VRF key beside its leanXMSS key.
- **AVX-512** stays.
- **Still private.**

Defaults chosen by the agent, open to veto:

- **A third public module, `vrf`.** A key can cover a range of slots, as leanVM's for test networks, though the
  official specification only has keys over all slots. The cache of a key is leanVM's, byte for byte.

## 2026-12-24

- **Name:** `libxmss`.
- **Goal:** as fast as possible at every operation, with input-output equivalence to the spec proven
  through Charon and Aeneas, as in libssz.
- **Deterministic signing** is one of the proven guarantees (G4).
- **Process:** a single roadmap, following Concrete, Stabileo and Spawned.
- **Soundness checks:** at least those of libssz (X-060 to X-066).
- **Private for now:** visible to the organization only. Work is committed directly to `main`. The CI
  workflow is written but off until the repository is public.
- **Licence:** MIT or Apache-2.0, as ethlambda.

Defaults chosen by the agent, open to veto:

- **Spec pin:** `ethereum/lean-xmss-specs` v0.2 (`85ea0cc29991a8fd3a25fc9ccba0f1282253f468`). The
  scheme is still being audited and may change.
- **Kernels** use Rust intrinsics, not assembly.
- **`Keygen::finish(next_leaf)`** takes where to go on signing, so that a restart cannot forget it. It
  always started at 0 before, which an internal review found to invite leaf reuse.
- **`Keygen::finish_registered(public, next_leaf)`** gives a signer only if the nodes make the registered
  key. leanVM and eth-xmss-vrf refuse other nodes when they load a key, and here the caller had to compare.
- **Public API:** `signer` and `scheme`. The other modules are public for the tests only, and hidden.
