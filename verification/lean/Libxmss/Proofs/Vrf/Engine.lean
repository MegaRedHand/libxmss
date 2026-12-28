import Libxmss.Proofs.Signer.Kinds
import Libxmss.Proofs.Vrf.Pairs
import Libxmss.Proofs.Vrf.Roots
import Libxmss.Proofs.Vrf.Verify

/-! # leanVRF: the engine's functions, on every kernel -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.Vrf

/-- `vrf_roots` gives the node above all slots of each of the next batches, one for each lane. -/
theorem roots.spec (e : dispatch.Engine) (seed : Array Std.U8 32#usize) (first : Std.U64)
    (h : first.val + 8 ≤ 2 ^ 54) :
    e.vrf_roots seed first ⦃ r => ∀ w, e.width = ok w → ∀ k < w.val,
      bytes r.val[k]!.val = pyNode (bytes seed.val) 10 (first.val + k) ⦄ := by
  obtain ⟨S, _, L, K, R⟩ := Engine.cases e
  rw [R.vrf_roots]
  refine WP.spec_mono (roots.lanes K seed first h) fun r hr w hw k hk ↦ hr k ?_
  rwa [← width_of hw R.width]

/-- `vrf_leaves` gives the leaves of `count` slots of a batch, and one of their secrets. -/
theorem leaf_run.spec (e : dispatch.Engine) (seed : Array Std.U8 32#usize) (batch : Std.U64)
    (skip count wanted : Std.Usize) (hb : batch.val < 2 ^ 53) (hc : skip.val + count.val ≤ 1024)
    (hw : wanted.val < count.val) :
    e.vrf_leaves seed batch skip count wanted ⦃ r =>
      bytes r.1.val = LeanVrf.secret (bytes seed.val) (1024 * batch.val + skip.val + wanted.val) ∧
        r.2.val.length = count.val ∧ ∀ i < count.val,
          bytes r.2.val[i]!.val = pyNode (bytes seed.val) 0 (1024 * batch.val + skip.val + i) ⦄ := by
  obtain ⟨S, _, L, K, R⟩ := Engine.cases e
  obtain ⟨T, _, M, K', h⟩ := R.vrf_leaves
  rw [h]
  exact leaf_run.lanes K K' seed batch skip count wanted hb hc hw

/-- `vrf_pairs` gives the nodes above whole pairs of nodes. -/
theorem pairs.spec (e : dispatch.Engine) (below : Slice (Array Std.U8 40#usize))
    (h : below.length < 2 ^ 32) :
    e.vrf_pairs below ⦃ r => r.val.length = below.length / 2 ∧
      ∀ i < below.length / 2, bytes r.val[i]!.val =
        LeanVrf.node (bytes below.val[2 * i]!.val) (bytes below.val[2 * i + 1]!.val) ⦄ := by
  obtain ⟨S, _, L, K, R⟩ := Engine.cases e
  rw [R.vrf_pairs]
  exact pairs.lanes K below h

/-- `vrf_verify` says of each claim what the specification says. -/
theorem engine_verify.spec (e : dispatch.Engine) (claims : Slice vrf_lanes.Claim) (w : Std.Usize)
    (hw : e.width = ok w) (h0 : 0 < claims.length) (h : claims.length ≤ w.val) :
    e.vrf_verify claims ⦃ r => ∀ (i : ℕ) (hi : i < claims.length) (root proof : Bytes)
      (slot : UInt64), ClaimIs claims.val[i] root slot proof →
        r.val[i]! = LeanVrf.verifyBytes root slot proof ⦄ := by
  obtain ⟨S, _, L, K, R⟩ := Engine.cases e
  obtain ⟨T, _, M, K', hc, e'⟩ := R.vrf_verify claims w hw h0 h
  rw [e']
  exact verify.lanes K' claims h0 hc

end libxmss.Proofs.Vrf
