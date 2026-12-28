import Libxmss.Proofs.Vrf.Key

/-! # leanVRF: the public verifiers -/

open Aeneas Aeneas.Std Result
open leanXMSS libxmss.Proofs.Hash
open leanXMSS.Spec (Bytes)

namespace libxmss.Proofs.Vrf

/-- `verify` is the specification's, on inputs of any length and at every slot. -/
theorem verify.spec (root : Slice Std.U8) (slot : Std.U64) (proof : Slice Std.U8) :
    vrf.verify root slot proof ⦃ r =>
      r = LeanVrf.verifyBytes (bytes root.val) (word slot) (bytes proof.val) ⦄ := by
  rw [vrf.verify]
  refine WP.spec_bind (Claim.new.spec root slot proof) fun o ho ↦ ?_
  cases o with
  | none =>
    refine (WP.spec_ok _).2 (verifyBytes_length _ _ _ ?_).symm
    simpa [bytes] using ho
  | some c =>
    simp only [dispatch.Engine.detect, lift, bind_ok]
    obtain ⟨w, hw, h0, -⟩ := width_pos dispatch.detected
    refine WP.spec_bind (engine_verify.spec _ _ w hw (by simp [Array.to_slice])
      (by simp [Array.to_slice]; omega)) fun r hr ↦ ?_
    refine WP.spec_mono (index.spec r 0#usize (by simp)) fun x hx ↦ ?_
    rw [hx]
    exact hr 0 (by simp [Array.to_slice]) _ _ _ (by simpa [Array.to_slice] using ho)

/-- `append` puts the first verdicts at the end. -/
theorem verdicts_loop.spec (valid : Array Bool 8#usize) (i stop c : Std.Usize)
    (hc : c.val = stop.val - i.val) (hi : i.val ≤ stop.val) (hc8 : c.val ≤ 8) (n : ℕ) :
    ∀ (out : alloc.vec.Vec Bool) (k : Std.Usize), k.val + n = c.val →
      out.val.length + n ≤ Usize.max →
      vrf.verify_batch_loop0_loop0 out i stop valid k ⦃ r =>
        r.val = out.val ++ (valid.val.take c.val).drop k.val ⦄ := by
  have h8 : valid.val.length = 8 := by simp
  induction n with
  | zero =>
    intro out k hn hl
    rw [vrf.verify_batch_loop0_loop0]
    refine WP.spec_bind (Usize.sub_spec (by omega)) fun d hd ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok, List.drop_eq_nil_of_le, List.append_nil]
    rw [List.length_take]; omega
  | succ n ih =>
    intro out k hn hl
    have hk : k.val < valid.val.length := by omega
    rw [vrf.verify_batch_loop0_loop0]
    refine WP.spec_bind (Usize.sub_spec (by omega)) fun d hd ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (Array.index_usize_spec valid k hk) fun b hb ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec out b (by omega)) fun out1 ho ↦ ?_
    refine WP.spec_bind (Usize.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    refine WP.spec_mono (ih out1 k1 (by omega) (by rw [ho]; simp; omega)) fun r hr ↦ ?_
    rw [hr, ho, hk1, List.append_assoc, List.singleton_append,
      List.drop_eq_getElem_cons (i := k.val) (by rw [List.length_take]; omega), List.getElem_take, hb]

/-- `out` holds the specification's verdicts on the first claims, one for each. -/
def Verdicts (claims : Slice vrf_lanes.Claim) (out : List Bool) : Prop :=
  ∀ i (hi : i < claims.length), i < out.length → ∀ (root proof : Bytes) (slot : UInt64),
    ClaimIs claims.val[i] root slot proof → out[i]! = LeanVrf.verifyBytes root slot proof

/-- The loop from claim `i` on adds the verdicts on the claims from `i` on. -/
theorem verify_batch_loop.spec (claims : Slice vrf_lanes.Claim) (k : dispatch.Engine)
    (width : Std.Usize) (hw : dispatch.Engine.width k = ok width) (h0 : 0 < width.val)
    (h8 : width.val ≤ 8) (n : ℕ) (out : alloc.vec.Vec Bool) (i : Std.Usize)
    (hn : claims.length ≤ i.val + n) (hi : i.val ≤ claims.length) (hl : out.val.length = i.val)
    (ho : Verdicts claims out.val) :
    vrf.verify_batch_loop0 claims k width out i ⦃ r =>
      r.val.length = claims.length ∧ Verdicts claims r.val ⦄ := by
  have hm : claims.length ≤ Usize.max := claims.property
  induction n generalizing out i with
  | zero =>
    have h : ¬ i < Slice.len claims := by scalar_tac
    rw [vrf.verify_batch_loop0, ite_eq_right h, WP.spec_ok]
    exact ⟨by omega, ho⟩
  | succ n ih =>
    rw [vrf.verify_batch_loop0]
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
    refine WP.spec_bind (engine_verify.spec k s width hw (by omega) (by omega)) fun a ha ↦ ?_
    obtain ⟨c, hc⟩ : ∃ c : Std.Usize, c.val = e.val - i.val := by
      obtain ⟨c, -, hc⟩ := exists_ok (Usize.sub_spec (x := e) (y := i) (by omega))
      exact ⟨c, by simpa using hc.1⟩
    refine WP.spec_bind (verdicts_loop.spec a i e c hc he0.le (by omega) c.val out 0#usize (by simp)
      (by omega)) fun out1 ho1 ↦ ?_
    have h8 : a.val.length = 8 := by simp
    have hl1 : out1.val.length = e.val := by
      rw [ho1]; simp; omega
    refine ih out1 e (by omega) he1 hl1 fun j hj hj' root proof slot hcl ↦ ?_
    by_cases hji : j < i.val
    · rw [← ho j hj (by omega) root proof slot hcl, ho1]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (hl ▸ hji)]
    · have hjs : j - i.val < s.length := by omega
      have := ha (j - i.val) hjs root proof slot (by
        convert hcl using 1
        simp only [hs, List.slice, List.getElem_take, List.getElem_drop]
        congr 1
        omega)
      rw [← this, ho1]
      simp only [List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hl]
      simp [show j - i.val < c.val by omega]

/-- A batch gives the specification's verdict on each claim, whatever the others are. -/
theorem verify_batch.spec (claims : Slice vrf_lanes.Claim) :
    vrf.verify_batch claims ⦃ out => out.val.length = claims.length ∧
      ∀ i (hi : i < claims.length) (root proof : Slice Std.U8) (slot : Std.U64),
        vrf_lanes.Claim.new root slot proof = ok (some claims.val[i]) →
        out.val[i]! = LeanVrf.verifyBytes (bytes root.val) (word slot) (bytes proof.val) ⦄ := by
  obtain ⟨w, hw, h0, h8⟩ := width_pos dispatch.detected
  simp only [vrf.verify_batch, dispatch.Engine.detect, bind_ok, hw]
  refine WP.spec_mono (verify_batch_loop.spec claims _ w hw h0 h8 claims.length _ 0#usize
    (by simp) (by simp) (by simp) (by simp [Verdicts])) fun out h ↦ ⟨h.1, ?_⟩
  intro i hi root proof slot hcl
  have := Claim.new.spec root slot proof
  rw [hcl, WP.spec_ok] at this
  exact h.2 i hi (h.1 ▸ hi) _ _ _ this

end libxmss.Proofs.Vrf
