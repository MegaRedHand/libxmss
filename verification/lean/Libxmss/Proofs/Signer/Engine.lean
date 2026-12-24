import Libxmss.Proofs.Lanes.Search
import Libxmss.Proofs.Lanes.Subtree
import Libxmss.Proofs.Lanes.Verify
import Libxmss.Proofs.Signer.Kinds

/-! # Every engine gives the same results, so it does not matter which one `detect` finds -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

/-- Every engine builds the specification's subtree. -/
theorem Engine.subtree.spec (k : dispatch.Engine) (p : Array Std.U8 20#usize)
    (seed : Array Std.U8 32#usize) (first height : Std.U32) (f : ℕ) (hh : height.val ≤ 10)
    (hf : first.val = f * 2 ^ height.val) (h : first.val + 8 ≤ 2 ^ 32)
    (h' : (f + 1) * 2 ^ height.val ≤ 2 ^ 32) (t : Array (Array Std.U64 3#usize) 2048#usize) :
    dispatch.Engine.subtree k p seed first height t
      ⦃ t' => TreeHolds t' (bytes p.val) (bytes seed.val) height.val f ⦄ := by
  obtain ⟨S, _, L, K, hk⟩ := Engine.cases k
  rw [hk.subtree]
  exact libxmss.Proofs.subtree.spec K p seed first height f hh hf h h' t

/-- Every engine finds the least accepted attempt of the range, or `to` if there is none. -/
theorem Engine.search.spec (k : dispatch.Engine) (p root : Array Std.U8 20#usize) (e : Std.U32)
    (m : Array Std.U8 40#usize) (r : Array Std.U8 20#usize) («from» «to» : Std.U64)
    (hle : «from».val ≤ «to».val) (hto : «to».val ≤ 2 ^ 33) :
    (do let block ← lanes.digest_block p root m e
        let n ← lanes.Counter.new r
        dispatch.Engine.search k block n «from» «to») ⦃ c =>
      let A := Accepted (bytes p.val) (bytes root.val) e.val (bytes m.val)
        (Spec.toNat (bytes r.val))
      «from».val ≤ c.val ∧ c.val ≤ «to».val ∧ (∀ i, «from».val ≤ i → i < c.val → ¬ A i) ∧
        (c.val < «to».val → A c.val) ⦄ := by
  obtain ⟨S, _, L, K, hk⟩ := Engine.cases k
  simp only [hk.search]
  exact libxmss.Proofs.search.spec K p root e m r «from» «to» hle hto

/-- Every engine opens the chains as the specification does. -/
theorem Engine.open.spec (k : dispatch.Engine) (p : Array Std.U8 20#usize)
    (seed : Array Std.U8 32#usize) (e : Std.U32) (x : Array Std.U8 80#usize)
    (hx : ∀ i < 80, x.val[i]!.val ≤ 3) :
    dispatch.Engine.open k p seed e x ⦃ r =>
      bytes r.val = (run (do
        let starts ← Spec.wotsSecrets (bytes p.val) (bytes seed.val) e.val
        starts.zipIdx.mapM fun (start, i) ↦
          Spec.chain (bytes p.val) e.val i start 0 ((digitList x).getD i 0))).flatten ⦄ := by
  obtain ⟨S, _, L, K, hk⟩ := Engine.cases k
  rw [hk.open]
  exact lanes_open.spec K p seed e x hx

/-- An engine verifies from 1 to 8 claims at a time. -/
theorem Engine.width.spec (k : dispatch.Engine) :
    dispatch.Engine.width k ⦃ w => 0 < w.val ∧ w.val ≤ 8 ⦄ := by
  obtain ⟨S, _, L, K, hk⟩ := Engine.cases k
  refine WP.spec_mono hk.width fun w hw ↦ ?_
  have h := K.width_dvd
  rw [hw]
  exact ⟨Nat.pos_of_dvd_of_pos h (by decide), Nat.le_of_dvd (by decide) h⟩

/-- Every engine gives the specification's verdict on each claim. -/
theorem Engine.verify.spec (k : dispatch.Engine) (claims : Slice lanes.Claim)
    (h0 : 0 < claims.length) (h : dispatch.Engine.width k ⦃ w => claims.length ≤ w.val ⦄) :
    dispatch.Engine.verify k claims ⦃ r => ∀ i (hi : i < claims.length), ∀ pk m sig : Slice Std.U8,
      lanes.Claim.new pk m sig = ok (some claims.val[i]) →
      r.val[i]! = run (Spec.verify (bytes pk.val) (bytes m.val) (bytes sig.val)) ⦄ := by
  obtain ⟨S, _, L, K, hk⟩ := Engine.cases k
  obtain ⟨w, hw, hw'⟩ := exists_ok hk.width
  rw [hw, WP.spec_ok] at h
  obtain ⟨T, _, M, K1, hv⟩ := hk.verify
  rw [hv claims w hw h0 h]
  exact lanes_verify.spec K K1 claims h0 (hw' ▸ h)

/-- Without claims, or with more than an engine verifies at a time, it accepts none. -/
theorem Engine.verify.refuses (k : dispatch.Engine) (claims : Slice lanes.Claim)
    (h : claims.length = 0 ∨ dispatch.Engine.width k ⦃ w => w.val < claims.length ⦄) :
    dispatch.Engine.verify k claims = ok (Array.repeat 8#usize false) := by
  unfold dispatch.Engine.verify
  by_cases h0 : claims.length = 0
  · simp [core.slice.Slice.is_empty, h0]
  obtain ⟨w, hw, h1⟩ := exists_ok (h.resolve_left h0)
  have h1 : Slice.len claims > w := by scalar_tac
  simp only [core.slice.Slice.is_empty, bind_ok, hw, ite_eq_left h1, ite_self]

end libxmss.Proofs
