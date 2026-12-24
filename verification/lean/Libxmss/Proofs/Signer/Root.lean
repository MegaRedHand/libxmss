import Libxmss.Proofs.Keygen
import Libxmss.Proofs.Signer.Engine

/-! # One node of the level that a key keeps -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

open Keygen (node)

/-- `1 << n` as a `usize`, for a small `n`. -/
theorem shift_one_usize.spec (n : Std.U32) (h : n.val ≤ 22) :
    (1#usize <<< n) ⦃ r => r.val = 2 ^ n.val ⦄ := by
  have hb : 32 ≤ UScalarTy.Usize.numBits := by have := System.Platform.numBits_eq; simp
  refine WP.spec_mono (UScalar.ShiftLeft_spec 1#usize n _ (by omega) rfl) fun r hr ↦ ?_
  have h1 : 2 ^ n.val < UScalar.size .Usize := by
    rw [UScalar.size]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [hr.1, Nat.shiftLeft_eq, show (1#usize : Std.Usize).val = 1 from rfl, Nat.one_mul,
    Nat.mod_eq_of_lt h1]

/-- The leaves below a node of level `min 10 b` of a key, and the lanes past them, are below
`2^32`. -/
theorem node_bounds {b j : ℕ} (hb : b ≤ 32) (hj : j < 2 ^ (b - min 10 b)) :
    j * 2 ^ min 10 b + 8 ≤ 2 ^ 32 ∧ (j + 1) * 2 ^ min 10 b ≤ 2 ^ 32 := by
  have h : (j + 1) * 2 ^ min 10 b ≤ 2 ^ 32 := by
    refine (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_, h⟩
  by_cases h10 : 10 ≤ b
  · rw [Nat.min_eq_left h10, Nat.succ_mul] at h
    rw [Nat.min_eq_left h10]
    exact (Nat.add_le_add_left (by decide) _).trans h
  · rw [Nat.min_eq_right (by omega), Nat.sub_self] at hj
    rw [Nat.lt_one_iff.1 hj, Nat.zero_mul]
    decide

/-- `signer::root` gives node `j` of level `height`. -/
theorem root.spec (k : dispatch.Engine) (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize)
    (height j : Std.U32) (hh : height.val ≤ 10) (h : j.val * 2 ^ height.val + 8 ≤ 2 ^ 32)
    (h' : (j.val + 1) * 2 ^ height.val ≤ 2 ^ 32) :
    signer.root k p seed height j
      ⦃ r => bytes r.val = node (bytes p.val) (bytes seed.val) height.val j.val ⦄ := by
  rw [signer.root]
  refine WP.spec_bind (U32.ShiftLeft_spec j height (by omega)) fun f hf ↦ ?_
  have hf : f.val = j.val * 2 ^ height.val := by
    rw [hf.1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    have : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
    omega
  refine WP.spec_bind (Engine.subtree.spec k p seed f height j.val hh hf (by omega) h' _)
    fun t ht ↦ ?_
  refine WP.spec_bind (level_start.spec height hh) fun i hi ↦ ?_
  have hlt : 0 < 2048 / 2 ^ height.val := by
    have : 2 ^ height.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hh
    exact Nat.div_pos (this.trans (by decide)) (by positivity)
  have hl : i.val < t.val.length := by
    have : t.val.length = 2048 := by simp
    omega
  refine WP.spec_bind (Array.index_usize_spec t i hl) fun w hw ↦ ?_
  have := ht height.val le_rfl 0 (by simp)
  rw [Nat.add_zero, ← hi, getElem!_pos t.val i.val hl, ← hw] at this
  simpa using hash_of.spec w _ this

end libxmss.Proofs
