import Libxmss.Proofs.Lanes.Hash.Lanes
import Libxmss.Proofs.Wots.Bytes

/-! # The chain secrets in the squeezed blocks -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Model leanXMSS.Keccak libxmss.Proofs.Hash

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- `squeeze` copies the rate of the state to block `b`. -/
theorem squeeze_loop_words (a : Array S 25#usize) (b : Std.Usize) (hb : b.val < 12)
    (out0 : Array S 204#usize) (n : ℕ) :
    ∀ (out : Array S 204#usize) (i : Std.Usize), i.val + n = 17 →
    (∀ q < 204, out.val[q]! = if 17 * b.val ≤ q ∧ q < 17 * b.val + i.val then
      a.val[q - 17 * b.val]! else out0.val[q]!) →
    lanes.squeeze_loop a out b i ⦃ r => ∀ q < 204, r.val[q]! =
      if 17 * b.val ≤ q ∧ q < 17 * b.val + 17 then a.val[q - 17 * b.val]! else out0.val[q]! ⦄ := by
  have hR : lanes.RATE_WORDS.val = 17 := by rw [lanes.RATE_WORDS]; rfl
  have h204 : (204#usize).val = 204 := rfl
  have h25 : (25#usize).val = 25 := rfl
  induction n with
  | zero =>
    intro out i hi ho
    rw [lanes.squeeze_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    rw [show i.val = 17 by omega] at ho
    exact ho
  | succ n ih =>
    intro out i hi ho
    rw [lanes.squeeze_loop, ite_eq_left (by scalar_tac), index_eq _ _ (by omega)]
    simp only [bind_ok]
    refine WP.spec_bind (UScalar.mul_spec (by rw [hR]; scalar_tac)) fun i1 hi1 ↦ ?_
    rw [hR] at hi1
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i2 hi2 ↦ ?_
    rw [update_eq _ _ _ (by omega)]
    simp only [bind_ok]
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i3 hi3 ↦ ?_
    have hi3 : i3.val = i.val + 1 := hi3
    refine ih _ i3 (by omega) fun q hq ↦ ?_
    rw [Array.set_val_eq, getElem!_set _ _ _ _ (by simp; omega)]
    by_cases hqi : q = i2.val
    · rw [ite_eq_left hqi, ite_eq_left (by omega), show q - 17 * b.val = i.val by omega]
    · rw [ite_eq_right hqi, ho q hq]
      by_cases h : 17 * b.val ≤ q ∧ q < 17 * b.val + i.val
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

omit [Inhabited S] in
/-- `low_half` keeps the first four bytes. -/
theorem low_half.spec (x : S) : lanes.low_half L x ⦃ r => ∀ k < K.width,
    K.lane r k = K.lane x k <<< (32 : ℕ).toUInt64 >>> (32 : ℕ).toUInt64 ⦄ := by
  unfold lanes.low_half
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t ht ↦ ?_
  refine WP.spec_mono (K.shr _ _ (by simp)) fun r hr k hk ↦ ?_
  rw [hr k hk, ht k hk]
  rfl

/-- The words of the squeezed blocks are the lanes of the output. -/
theorem output_lane (s : KeccakState) (n q : ℕ) (h : 8 * q + 8 ≤ n) :
    lane (keccakF1600^[q / 17] s) (q % 17) =
      littleEndianLane ((List.range n).map (outByte s)) q := by
  rw [littleEndianLane_eq, pack_of_word (lane _ _)]
  refine packF_congr fun t ht ↦ ?_
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, outByte,
    stateByte, show (8 * q + t) / 136 = q / 17 by omega,
    show (8 * q + t) % 136 / 8 = q % 17 by omega, show (8 * q + t) % 136 % 8 = t by omega]

/-- Byte `t` of chunk `i`. -/
theorem chunk_getD (O : Bytes) (i t : ℕ) : (Wots.chunk O i).getD t 0 =
    if t < 20 then O.getD (20 * i + t) 0 else 0 := by
  rw [Wots.chunk, List.getD_eq_getElem?_getD, List.getElem?_take]
  split_ifs
  · rw [List.getElem?_drop, List.getD_eq_getElem?_getD, Nat.mul_comm]
  · rfl

/-- `take` returns the 20 bytes of a secret. -/
theorem take.spec (words : Array S 204#usize) (i : Std.Usize) (hi : i.val < 80) :
    lanes.take L words i ⦃ v => ∀ k < K.width, ∀ O : Bytes, O.length = 1600 →
      (∀ q < 200, K.lane words.val[q]! k = littleEndianLane O q) →
      K.Holds v k (Wots.chunk O i.val) ⦄ := by
  have h204 : (204#usize).val = 204 := rfl
  unfold lanes.take
  refine WP.spec_bind (UScalar.mul_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
  replace hi1 : i1.val = 5 * i.val := hi1
  step as ⟨a, ha⟩
  rw [index_eq _ _ (by omega)]
  simp only [bind_ok]
  refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i2 hi2 ↦ ?_
  replace hi2 : i2.val = a.val + 1 := hi2
  rw [index_eq _ _ (by omega)]
  simp only [bind_ok]
  refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i3 hi3 ↦ ?_
  replace hi3 : i3.val = a.val + 2 := hi3
  rw [index_eq _ _ (by omega)]
  simp only [lift, bind_ok]
  have hand : (i &&& 1#usize).val = i.val % 2 := by
    rw [UScalar.val_and]; exact Nat.and_one_is_mod _
  have done : ∀ (v0 v1 v2 : S) (h) (k : ℕ) (O : Bytes), O.length = 1600 →
      K.lane v0 k = littleEndianLane (Wots.chunk O i.val) 0 →
      K.lane v1 k = littleEndianLane (Wots.chunk O i.val) 1 →
      K.lane v2 k = littleEndianLane (Wots.chunk O i.val) 2 →
      K.Holds (Array.make 3#usize [v0, v1, v2] h) k (Wots.chunk O i.val) :=
    fun v0 v1 v2 h k O hO h0 h1 h2 ↦ by
      rw [K.holds_make, h0, h1, h2]
      exact value_of_lanes _ (by rw [Wots.chunk, List.length_take, List.length_drop]; omega)
  by_cases heven : i.val % 2 = 0
  · rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (low_half.spec K _) fun t ht ↦ ?_
    rw [WP.spec_ok]
    intro k hk O hO hw
    refine done _ _ _ _ k O hO ?_ ?_ ?_
    · rw [hw _ (by omega)]
      refine lane_congr fun t ht ↦ ?_
      rw [chunk_getD, ite_eq_left (by omega)]
      exact congrArg (O.getD · 0) (by omega)
    · rw [hw _ (by omega)]
      refine lane_congr fun t ht ↦ ?_
      rw [chunk_getD, ite_eq_left (by omega)]
      exact congrArg (O.getD · 0) (by omega)
    · rw [ht k hk, hw _ (by omega), lane_shl _ _ 4 (by decide), packF_shr _ 4 (by decide),
        littleEndianLane_eq]
      refine packF_congr fun t ht ↦ ?_
      rw [chunk_getD]
      by_cases h : t < 4
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        exact congrArg (O.getD · 0) (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (by scalar_tac)]
    refine WP.spec_bind (K.shr _ _ (by simp)) fun t0 h0 ↦ ?_
    refine WP.spec_bind (K.shl _ _ (by simp)) fun t1 h1 ↦ ?_
    refine WP.spec_bind (K.xor _ _) fun t2 h2 ↦ ?_
    refine WP.spec_bind (K.shr _ _ (by simp)) fun t3 h3 ↦ ?_
    refine WP.spec_bind (K.shl _ _ (by simp)) fun t4 h4 ↦ ?_
    refine WP.spec_bind (K.xor _ _) fun t5 h5 ↦ ?_
    refine WP.spec_bind (K.shr _ _ (by simp)) fun t6 h6 ↦ ?_
    rw [WP.spec_ok]
    intro k hk O hO hw
    have pair : ∀ (q c : ℕ), c < 2 → 8 * q + 4 = 20 * i.val + 8 * c →
        littleEndianLane O q >>> (32 : ℕ).toUInt64 ^^^
          littleEndianLane O (q + 1) <<< (32 : ℕ).toUInt64 =
        littleEndianLane (Wots.chunk O i.val) c := fun q c hc hq ↦ by
      rw [lane_shl _ _ 4 (by decide), lane_shr _ _ 4 (by decide), packF_xor, littleEndianLane_eq]
      refine packF_congr fun t ht ↦ ?_
      rw [show (Wots.chunk O i.val).getD (8 * c + t) 0 = O.getD (20 * i.val + (8 * c + t)) 0 by
        rw [chunk_getD, ite_eq_left (by omega)]]
      by_cases h : t < 4
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), UInt8.xor_zero]
        exact congrArg (O.getD · 0) (by omega)
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), UInt8.zero_xor]
        exact congrArg (O.getD · 0) (by omega)
    refine done _ _ _ _ k O hO ?_ ?_ ?_
    · rw [h2 k hk, h0 k hk, h1 k hk, hw _ (by omega), hw _ (by omega), hi2]
      exact pair _ 0 (by decide) (by omega)
    · rw [h5 k hk, h3 k hk, h4 k hk, hw _ (by omega), hw _ (by omega), hi2, hi3]
      exact pair _ 1 (by decide) (by omega)
    · rw [h6 k hk, hw _ (by omega), littleEndianLane_eq (Wots.chunk O i.val)]
      refine (lane_shr _ _ 4 (by decide)).trans (packF_congr fun t ht ↦ ?_)
      rw [chunk_getD]
      by_cases h : t < 4
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        exact congrArg (O.getD · 0) (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end libxmss.Proofs
