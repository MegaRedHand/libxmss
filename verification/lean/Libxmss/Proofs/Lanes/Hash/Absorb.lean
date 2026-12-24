import Libxmss.Proofs.Lanes.Hash.Leaf

/-! # The blocks of a leaf's message -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Model leanXMSS.Keccak libxmss.Proofs.Hash

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- Lane `k` of a state, as the specification's state. -/
theorem lane_ofFn (a : Array S 25#usize) (k i : ℕ) (hi : i < 25) :
    lane (Vector.ofFn fun i : Fin 25 ↦ K.lane a.val[i.val]! k) i = K.lane a.val[i]! k := by
  rw [lane_eq _ _ hi, Vector.getElem_ofFn]

/-- `absorb` XORs a block of the message into the rate. -/
theorem absorb_loop_words (m : Array S 221#usize) (b : Std.Usize) (hb : b.val < 13)
    (a0 : Array S 25#usize) (n : ℕ) : ∀ (a : Array S 25#usize) (i : Std.Usize), i.val + n = 17 →
    (∀ k < K.width, ∀ j < 25, K.lane a.val[j]! k = if j < i.val then
      K.lane a0.val[j]! k ^^^ K.lane m.val[17 * b.val + j]! k else K.lane a0.val[j]! k) →
    lanes.absorb_loop L m b a i ⦃ r => ∀ k < K.width, ∀ j < 25, K.lane r.val[j]! k = if j < 17 then
      K.lane a0.val[j]! k ^^^ K.lane m.val[17 * b.val + j]! k else K.lane a0.val[j]! k ⦄ := by
  have hR : lanes.RATE_WORDS.val = 17 := by rw [lanes.RATE_WORDS]; rfl
  have h221 : (221#usize).val = 221 := rfl
  have h25 : (25#usize).val = 25 := rfl
  induction n with
  | zero =>
    intro a i hi ha
    rw [lanes.absorb_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    rw [show i.val = 17 by omega] at ha
    exact ha
  | succ n ih =>
    intro a i hi ha
    rw [lanes.absorb_loop, ite_eq_left (by scalar_tac), index_eq _ _ (by omega)]
    simp only [bind_ok]
    refine WP.spec_bind (UScalar.mul_spec (by rw [hR]; scalar_tac)) fun i1 hi1 ↦ ?_
    rw [hR] at hi1
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i2 hi2 ↦ ?_
    rw [index_eq _ _ (by omega)]
    simp only [bind_ok]
    refine WP.spec_bind (K.xor _ _) fun t ht ↦ ?_
    rw [update_eq _ _ _ (by omega)]
    simp only [bind_ok]
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i3 hi3 ↦ ?_
    have hi3 : i3.val = i.val + 1 := hi3
    refine ih _ i3 (by omega) fun k hk j hj ↦ ?_
    rw [Array.set_val_eq, getElem!_set _ _ _ _ (by simp; omega)]
    by_cases hji : j = i.val
    · rw [ite_eq_left hji, ite_eq_left (by omega), ht k hk, ha k hk _ (by omega),
        ite_eq_right (by omega), hi2, hi1, hji]
    · rw [ite_eq_right hji, ha k hk j hj]
      by_cases h : j < i.val
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- `absorb`, for a block of the message that holds the bytes `l`. -/
theorem absorb_words (m : Array S 221#usize) (b : Std.Usize) (hb : b.val < 13)
    (a : Array S 25#usize) :
    lanes.absorb L a m b ⦃ r => ∀ k < K.width, ∀ l : Bytes,
      (∀ j < 17, K.lane m.val[17 * b.val + j]! k = littleEndianLane l j) →
      (Vector.ofFn fun i : Fin 25 ↦ K.lane r.val[i.val]! k) =
        xorBlock (Vector.ofFn fun i : Fin 25 ↦ K.lane a.val[i.val]! k) l ⦄ := by
  refine WP.spec_mono (absorb_loop_words K m b hb a 17 a 0#usize rfl fun k _ j _ ↦ by
    rw [ite_eq_right (by simp)]) fun r hr k hk l hl ↦ ?_
  refine Vector.ext fun i hi ↦ ?_
  rw [Vector.getElem_ofFn, hr k hk i hi, xorBlock, Vector.getElem_ofFn]
  simp only [lane_ofFn K a k i hi]
  split_ifs with h
  · rw [hl i h]
  · rfl

/-- Block `b` of a leaf's message, before the last one, is block `b` of the hash's input. -/
theorem leaf_block (d Z : Bytes) (hd : d.length = 1642) (b j : ℕ) (hb : b < 12) (hj : j < 17) :
    littleEndianLane (d ++ Z) (17 * b + j) =
      littleEndianLane ((d.drop (136 * b)).take 136) j := by
  refine lane_congr fun t ht ↦ ?_
  rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop]
  congr 2
  omega

/-- The last block of a leaf's message is the padded end of the hash's input. -/
theorem leaf_last (d : Bytes) (hd : d.length = 1642) (j : ℕ) :
    littleEndianLane (d ++ (0x01 :: (List.replicate 124 0 ++ [0x80]))) (17 * 12 + j) =
      littleEndianLane (padBlock 0x01 (d.drop 1632)) j := by
  have hl : (d.drop 1632).length = 10 := by rw [List.length_drop, hd]
  refine lane_congr fun t ht ↦ ?_
  rw [padBlock_eq _ _ (by omega), hl]
  by_cases h : 8 * j + t < 10
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega),
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2
    omega
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hd,
      hl, show 8 * (17 * 12 + j) + t - 1642 = 8 * j + t - 10 by omega]

end libxmss.Proofs
