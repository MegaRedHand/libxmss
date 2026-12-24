import Libxmss.Proofs.Lanes.Hash.Values

/-! # Registers loaded lane by lane -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec libxmss.Proofs.Hash

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

omit [Inhabited S] in
theorem consecutive_loop.spec (first : Std.U32) (h : first.val + K.width ≤ 2 ^ 32) (n : ℕ) :
    ∀ (x : Array Std.U64 8#usize) (k : Std.Usize), k.val + n = K.width →
      (∀ j < k.val, word x.val[j]! = field (first.val + j)) →
      lanes.consecutive_loop L first x k
        ⦃ r => ∀ j < K.width, word r.val[j]! = field (first.val + j) ⦄ := by
  have h8 : K.width ≤ 8 := Nat.le_of_dvd (by decide) K.width_dvd
  induction n with
  | zero =>
    intro x k hk hx
    rw [lanes.consecutive_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    exact fun j hj ↦ hx j (by omega)
  | succ n ih =>
    intro x k hk hx
    rw [lanes.consecutive_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    simp only [lift, bind_ok]
    have hc : (UScalar.cast .U32 k).val = k.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U32 k (by simp; omega)
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i hi ↦ ?_
    refine WP.spec_bind (swap.spec i) fun s hs ↦ ?_
    refine WP.spec_bind (Array.update_spec x k s (by scalar_tac)) fun x' hx' ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k' hk' ↦ ?_
    have hk' : k'.val = k.val + 1 := by simpa using hk'
    refine ih x' k' (by omega) fun j hj ↦ ?_
    subst hx'
    by_cases hjk : j = k.val
    · subst hjk
      have : k.val < x.val.length := by simp; omega
      rw [Array.set_val_eq, getElem!_set _ _ _ _ this, ite_eq_left rfl, hs, hi, hc]
    · rw [Array.set_val_eq, getElem!_set _ _ _ _ (by simp; omega), ite_eq_right hjk]
      exact hx j (by omega)

omit [Inhabited S] in
theorem consecutive.spec (first : Std.U32) (h : first.val + K.width ≤ 2 ^ 32) :
    lanes.consecutive L first ⦃ r => ∀ k < K.width, K.lane r k = field (first.val + k) ⦄ := by
  have h8 : K.width ≤ 8 := Nat.le_of_dvd (by decide) K.width_dvd
  unfold lanes.consecutive
  refine WP.spec_bind (consecutive_loop.spec K first h K.width _ 0#usize (by simp)
    fun j hj ↦ by simp at hj) fun x hx ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_mono (K.load _ 0#usize (by simpa using h8)) fun r hr k hk ↦ ?_
  rw [hr k hk, ← hx k hk]
  simp [Array.to_slice]

omit [Inhabited S] in
theorem load_loop.spec (x : Array (Array Std.U64 3#usize) 8#usize) (n : ℕ) :
    ∀ (a b c : Array Std.U64 8#usize) (k : Std.Usize), k.val + n = K.width →
      (∀ j < k.val, a.val[j]! = x.val[j]!.val[0]! ∧ b.val[j]! = x.val[j]!.val[1]! ∧
        c.val[j]! = x.val[j]!.val[2]!) →
      lanes.load_loop L x a b c k ⦃ r => ∀ j < K.width, r.1.val[j]! = x.val[j]!.val[0]! ∧
        r.2.1.val[j]! = x.val[j]!.val[1]! ∧ r.2.2.val[j]! = x.val[j]!.val[2]! ⦄ := by
  have h8 : K.width ≤ 8 := Nat.le_of_dvd (by decide) K.width_dvd
  induction n with
  | zero =>
    intro a b c k hk hx
    rw [lanes.load_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    exact fun j hj ↦ hx j (by omega)
  | succ n ih =>
    intro a b c k hk hx
    have hk8 : k.val < 8 := by omega
    rw [lanes.load_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (Array.index_usize_spec x k (by simpa using hk8)) fun v hv ↦ ?_
    refine WP.spec_bind (Array.index_usize_spec v _ (by simp)) fun v0 h0 ↦ ?_
    refine WP.spec_bind (Array.update_spec a k v0 (by simpa using hk8)) fun a' ha' ↦ ?_
    refine WP.spec_bind (Array.index_usize_spec v _ (by simp)) fun v1 h1 ↦ ?_
    refine WP.spec_bind (Array.update_spec b k v1 (by simpa using hk8)) fun b' hb' ↦ ?_
    refine WP.spec_bind (Array.index_usize_spec v _ (by simp)) fun v2 h2 ↦ ?_
    refine WP.spec_bind (Array.update_spec c k v2 (by simpa using hk8)) fun c' hc' ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k' hk' ↦ ?_
    have hk' : k'.val = k.val + 1 := by simpa using hk'
    refine ih a' b' c' k' (by omega) fun j hj ↦ ?_
    subst ha' hb' hc'
    simp only [Array.set_val_eq]
    rw [getElem!_set _ _ _ _ (by simpa using hk8), getElem!_set _ _ _ _ (by simpa using hk8),
      getElem!_set _ _ _ _ (by simpa using hk8)]
    by_cases hjk : j = k.val
    · subst hjk
      have hv' : x.val[k.val]! = v := by rw [hv]; exact getElem!_pos ..
      simp only [ite_true, hv', h0, h1, h2]
      refine ⟨(getElem!_pos ..).symm, (getElem!_pos ..).symm, (getElem!_pos ..).symm⟩
    · simp only [hjk, ite_false]
      exact hx j (by omega)

theorem lanes_load.spec (x : Array (Array Std.U64 3#usize) 8#usize) :
    lanes.load L x ⦃ r => ∀ k < K.width, ∀ h, Holds x.val[k]! h → K.Holds r k h ⦄ := by
  have h8 : K.width ≤ 8 := Nat.le_of_dvd (by decide) K.width_dvd
  unfold lanes.load
  refine WP.spec_bind (load_loop.spec K x K.width _ _ _ 0#usize (by simp)
    fun j hj ↦ by simp at hj) ?_
  rintro ⟨a, b, c⟩ habc
  simp only [lift, bind_ok]
  refine WP.spec_bind (K.load _ 0#usize (by simpa using h8)) fun a' ha ↦ ?_
  refine WP.spec_bind (K.load _ 0#usize (by simpa using h8)) fun b' hb ↦ ?_
  refine WP.spec_bind (K.load _ 0#usize (by simpa using h8)) fun c' hc ↦ ?_
  rw [WP.spec_ok]
  intro k hk h hh
  obtain ⟨e0, e1, e2⟩ := habc k hk
  have ha := ha k hk
  have hb := hb k hk
  have hc := hc k hk
  simp only [to_slice_val, UScalar.ofNatCore_val_eq, Nat.zero_add] at ha hb hc e0 e1 e2
  rw [K.holds_make, ha, hb, hc, e0, e1, e2]
  exact hh

end libxmss.Proofs
