import Libxmss.Proofs.Signer.Engine

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

/-- The fast verifier is the specification's, on inputs of any length. -/
theorem signer.verify.spec (pk m sig : Slice Std.U8) :
    signer.verify pk m sig ⦃ b =>
      b = run (Spec.verify (bytes pk.val) (bytes m.val) (bytes sig.val)) ⦄ := by
  rw [signer.verify]
  obtain ⟨o, ho, -, hn⟩ := exists_ok (Claim.new.spec pk m sig)
  rw [ho, bind_ok]
  cases o with
  | none => rw [WP.spec_ok]; exact (hn rfl).symm
  | some claim =>
    simp only [dispatch.Engine.detect, lift, bind_ok]
    have hw := Engine.width.spec dispatch.detected
    refine WP.spec_bind (Engine.verify.spec _ _ (by simp [Array.to_slice])
      (WP.spec_mono hw fun w h ↦ by simp [Array.to_slice]; omega)) fun r hr ↦ ?_
    refine WP.spec_mono (Array.index_usize_spec r 0#usize (by simp)) fun b hb ↦ ?_
    have h := hr 0 (by simp [Array.to_slice]) pk m sig (by simpa [Array.to_slice] using ho)
    rw [← h, hb]
    simp

/-- `append` puts the first `count` verdicts at the end. -/
theorem append_loop.spec (valid : Array Bool 8#usize) (count : Std.Usize) (hc : count.val ≤ 8)
    (n : ℕ) (out : alloc.vec.Vec Bool) (k : Std.Usize) (hn : k.val + n = count.val)
    (hl : out.val.length + n ≤ Usize.max) :
    signer.append_loop out valid count k ⦃ r =>
      r.val = out.val ++ (valid.val.take count.val).drop k.val ⦄ := by
  have h8 : valid.val.length = 8 := by simp
  induction n generalizing out k with
  | zero =>
    have h : ¬ k < count := by scalar_tac
    rw [signer.append_loop, ite_eq_right h, WP.spec_ok, List.drop_eq_nil_of_le, List.append_nil]
    rw [List.length_take]; omega
  | succ n ih =>
    have h : k < count := by scalar_tac
    have hk : k.val < valid.val.length := by omega
    rw [signer.append_loop, ite_eq_left h]
    refine WP.spec_bind (Array.index_usize_spec valid k hk) fun b hb ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec out b (by scalar_tac)) fun out1 ho ↦ ?_
    refine WP.spec_bind (Usize.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    refine WP.spec_mono (ih out1 k1 (by omega) (by rw [ho]; simp; omega)) fun r hr ↦ ?_
    rw [hr, ho, hk1, List.append_assoc, List.singleton_append,
      List.drop_eq_getElem_cons (i := k.val) (by rw [List.length_take]; omega), List.getElem_take,
      hb]

/-- `out` holds the specification's verdicts on the first claims, one for each. -/
def Verdicts (claims : Slice lanes.Claim) (out : List Bool) : Prop :=
  ∀ i (hi : i < claims.length), i < out.length → ∀ pk m sig : Slice Std.U8,
    lanes.Claim.new pk m sig = ok (some claims.val[i]) →
    out[i]! = run (Spec.verify (bytes pk.val) (bytes m.val) (bytes sig.val))

/-- The loop from claim `i` on adds the verdicts on the claims from `i` on. -/
theorem verify_batch_loop.spec (claims : Slice lanes.Claim) (k : dispatch.Engine)
    (width : Std.Usize) (hw : dispatch.Engine.width k = ok width) (h0 : 0 < width.val)
    (h8 : width.val ≤ 8) (n : ℕ) (out : alloc.vec.Vec Bool) (i : Std.Usize)
    (hn : claims.length ≤ i.val + n) (hi : i.val ≤ claims.length) (hl : out.val.length = i.val)
    (ho : Verdicts claims out.val) :
    signer.verify_batch_loop claims k width out i ⦃ r =>
      r.val.length = claims.length ∧ Verdicts claims r.val ⦄ := by
  have hm : claims.length ≤ Usize.max := claims.property
  induction n generalizing out i with
  | zero =>
    have h : ¬ i < Slice.len claims := by scalar_tac
    rw [signer.verify_batch_loop, ite_eq_right h, WP.spec_ok]
    exact ⟨by omega, ho⟩
  | succ n ih =>
    rw [signer.verify_batch_loop]
    by_cases h : i < Slice.len claims
    swap
    · rw [ite_eq_right h, WP.spec_ok]
      exact ⟨by scalar_tac, ho⟩
    have hlt : i.val < claims.length := by scalar_tac
    rw [ite_eq_left h]
    refine WP.spec_bind (Usize.sub_spec (by scalar_tac)) fun i3 hi3 ↦ ?_
    have hi3 : i3.val = claims.length - i.val := by simpa using hi3.1
    refine WP.spec_bind (Pₘ := fun e : Std.Usize ↦ i.val < e.val ∧ e.val ≤ claims.length ∧
      e.val - i.val ≤ width.val) ?_ fun e ⟨he0, he1, he2⟩ ↦ ?_
    · by_cases hs : i3 < width
      · rw [ite_eq_left hs, WP.spec_ok]
        have : i3.val < width.val := by scalar_tac
        have : (Slice.len claims).val = claims.length := by simp
        omega
      · rw [ite_eq_right hs]
        have : width.val ≤ i3.val := by scalar_tac
        refine WP.spec_mono (Usize.add_spec (by omega)) fun e he ↦ ?_
        omega
    simp only [Slice.index_SliceIndexRangeUsizeSliceInst]
    refine WP.spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _
      (by simp; omega) (by simpa using he1)) fun s ⟨hs, hsl⟩ ↦ ?_
    simp only at hs hsl
    refine WP.spec_bind (Engine.verify.spec k s (by omega) (by rw [hw, WP.spec_ok]; omega))
      fun a ha ↦ ?_
    refine WP.spec_bind (Usize.sub_spec (by scalar_tac)) fun c hc ↦ ?_
    have hc : c.val = e.val - i.val := by simpa using hc.1
    refine WP.spec_bind (append_loop.spec a c (by omega) c.val out 0#usize (by simp) (by omega))
      fun out1 ho1 ↦ ?_
    have h8 : a.val.length = 8 := by simp
    have hl1 : out1.val.length = e.val := by
      rw [ho1]; simp; omega
    refine ih out1 e (by omega) he1 hl1 fun j hj hj' pk m sig hcl ↦ ?_
    by_cases hji : j < i.val
    · rw [← ho j hj (by omega) pk m sig hcl, ho1]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (hl ▸ hji)]
    · have hjs : j - i.val < s.length := by omega
      have := ha (j - i.val) hjs pk m sig (by
        rw [hcl]
        congr 2
        simp only [hs, List.slice, List.getElem_take, List.getElem_drop]
        congr 1
        omega)
      rw [← this, ho1]
      simp only [List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hl]
      simp [show j - i.val < c.val by omega]

/-- A batch gives the specification's verdict on each signature, whatever the others are. -/
theorem signer.verify_batch.spec (claims : Slice lanes.Claim) :
    signer.verify_batch claims ⦃ out => out.val.length = claims.length ∧
      ∀ i (hi : i < claims.length), ∀ pk m sig : Slice Std.U8,
        lanes.Claim.new pk m sig = ok (some claims.val[i]) →
        out.val[i]! = run (Spec.verify (bytes pk.val) (bytes m.val) (bytes sig.val)) ⦄ := by
  obtain ⟨w, hw, h0, h8⟩ := exists_ok (Engine.width.spec dispatch.detected)
  simp only [signer.verify_batch, dispatch.Engine.detect, bind_ok, hw]
  refine WP.spec_mono (verify_batch_loop.spec claims _ w hw h0 h8 claims.length _ 0#usize
    (by simp) (by simp) (by simp) (by simp [Verdicts])) fun out h ↦ ⟨h.1, fun i hi ↦ ?_⟩
  exact h.2 i hi (h.1 ▸ hi)

end libxmss.Proofs
