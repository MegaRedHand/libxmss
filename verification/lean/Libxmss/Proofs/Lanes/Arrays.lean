import Libxmss.Proofs.Lanes.Hash

/-! # Arrays, and values taken out of their lanes -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

omit [Inhabited S] in
theorem Lawful.width_pos : 0 < K.width := Nat.pos_of_dvd_of_pos K.width_dvd (by decide)

omit [Inhabited S] in
theorem Lawful.width_le : K.width ≤ 8 := Nat.le_of_dvd (by decide) K.width_dvd

omit [Inhabited S] in
theorem Lawful.width_cases : K.width = 1 ∨ K.width = 2 ∨ K.width = 4 ∨ K.width = 8 := by
  have h := K.width_dvd
  have h8 := K.width_le
  generalize K.width = w at *
  interval_cases w <;> omega

/-- Reading an array. -/
theorem index.spec {α : Type} [Inhabited α] {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (h : i.val < n.val) : Array.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ := by
  have hl : i.val < a.val.length := by simpa using h
  refine WP.spec_mono (Array.index_usize_spec a i (by simpa using h)) fun x hx ↦ ?_
  rw [hx, getElem!_pos a.val i.val hl]

/-- Writing an array. -/
theorem update.spec {α : Type} [Inhabited α] {n : Std.Usize} (a : Array α n) (i : Std.Usize) (x : α)
    (h : i.val < n.val) :
    Array.update a i x ⦃ b => ∀ k, b.val[k]! = if k = i.val then x else a.val[k]! ⦄ := by
  have hl : i.val < a.val.length := by simpa using h
  refine WP.spec_mono (Array.update_spec a i x (by simpa using h)) fun b hb k ↦ ?_
  rw [hb, Array.set_val_eq]
  by_cases hk : k = i.val
  · subst hk
    rw [ite_eq_left rfl, getElem!_pos _ _ (by simpa using hl), List.getElem_set_self]
  · rw [ite_eq_right hk]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]

theorem repeat_get {α : Type} [Inhabited α] (n : Std.Usize) (x : α) (k : ℕ) (h : k < n.val) :
    (Array.repeat n x).val[k]! = x := by
  rw [Array.repeat_val, getElem!_pos _ _ (by simpa using h), List.getElem_replicate]

theorem cast_u32.spec (x : Std.Usize) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x (by simpa using h)

include K in
/-- `lane` gives what the lane holds, if it holds a value at all. -/
theorem lane_any.spec (v : Array S 3#usize) (k : Std.Usize) (hk : k.val < K.width) :
    lanes.lane L v k ⦃ w => ∀ h, K.Holds v k.val h → Holds w h ⦄ := by
  rw [lanes.lane]
  refine WP.spec_bind (index.spec v 0#usize (by simp)) fun t ht ↦ ?_
  refine WP.spec_bind (K.get t k hk) fun x hx ↦ ?_
  refine WP.spec_bind (index.spec v 1#usize (by simp)) fun t1 ht1 ↦ ?_
  refine WP.spec_bind (K.get t1 k hk) fun y hy ↦ ?_
  refine WP.spec_bind (index.spec v 2#usize (by simp)) fun t2 ht2 ↦ ?_
  refine WP.spec_bind (K.get t2 k hk) fun z hz ↦ ?_
  rw [WP.spec_ok]
  rintro h ⟨h1, h2⟩
  subst ht ht1 ht2
  have e0 : (0#usize).val = 0 := rfl
  have e1 : (1#usize).val = 1 := rfl
  have e2 : (2#usize).val = 2 := rfl
  rw [e0] at hx
  rw [e1] at hy
  rw [e2] at hz
  rw [← hx, ← hy, ← hz] at h1
  rw [← hz] at h2
  exact ⟨h1, h2⟩

end libxmss.Proofs
