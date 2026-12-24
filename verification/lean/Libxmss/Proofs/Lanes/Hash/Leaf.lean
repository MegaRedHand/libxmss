import Libxmss.Proofs.Lanes.Hash.Lanes

/-! # The message of a leaf, and putting a chain end in -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Keccak libxmss.Proofs.Hash

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- Lane `k` of a leaf's message is the padded input for the key `P`, `e'`, with the chain ends
`ends` put in and zeros for the others. -/
def Filled (m : Array S 221#usize) (k : ℕ) (P : Bytes) (e' : ℕ) (ends : List Bytes) : Prop :=
  (List.range 221).flatMap (fun i ↦ Keccak.wordBytes (K.lane m.val[i]! k)) =
    P ++ Spec.adrs Spec.WOTS_PK e' ++ ends.flatten ++ List.replicate (20 * (80 - ends.length)) 0 ++
      [0x01] ++ List.replicate 124 0 ++ [0x80]

/-- `Filled`, word by word. -/
theorem filled_iff (m : Array S 221#usize) (k : ℕ) (P : Bytes) (e' : ℕ) (ends : List Bytes) :
    Filled K m k P e' ends ↔
      (P ++ Spec.adrs Spec.WOTS_PK e' ++ ends.flatten ++
        List.replicate (20 * (80 - ends.length)) 0 ++ [0x01] ++ List.replicate 124 0 ++
          [0x80]).length = 8 * 221 ∧ ∀ i < 221, K.lane m.val[i]! k =
      littleEndianLane (P ++ Spec.adrs Spec.WOTS_PK e' ++ ends.flatten ++
        List.replicate (20 * (80 - ends.length)) 0 ++ [0x01] ++ List.replicate 124 0 ++ [0x80]) i :=
  flatMap_words _ _ _

theorem adrs_length (t a b c : ℕ) : (Spec.adrs t a b c).length = 22 := rfl

/-- Byte `j` of a string with 20 zeros at byte `n` replaced by `x`. -/
theorem getD_put (B C x : Bytes) (hx : x.length = 20) (j : ℕ) :
    (B ++ x ++ C).getD j 0 = (B ++ List.replicate 20 0 ++ C).getD j 0 ^^^
      (if B.length ≤ j then x.getD (j - B.length) 0 else 0) := by
  simp only [List.append_assoc]
  by_cases h : B.length ≤ j
  · rw [ite_eq_left h, List.getD_append_right _ _ _ _ h, List.getD_append_right _ _ _ _ h]
    by_cases h2 : j - B.length < 20
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by simpa using h2),
        show (List.replicate 20 (0 : UInt8)).getD (j - B.length) 0 = 0 by
          rw [List.getD_eq_getElem _ _ (by simpa using h2), List.getElem_replicate], UInt8.zero_xor]
    · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by simpa using h2), List.length_replicate, hx,
        List.getD_eq_default x _ (by omega), UInt8.xor_zero]
  · rw [ite_eq_right h, List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega),
      UInt8.xor_zero]

/-- The lanes of a string with 20 zeros replaced by `x`. -/
theorem lane_put (B C x : Bytes) (hx : x.length = 20) (q : ℕ) :
    littleEndianLane (B ++ x ++ C) q = littleEndianLane (B ++ List.replicate 20 0 ++ C) q ^^^
      packF fun t ↦ if B.length ≤ 8 * q + t then x.getD (8 * q + t - B.length) 0 else 0 := by
  rw [littleEndianLane_eq, littleEndianLane_eq, packF_xor]
  exact packF_congr fun t _ ↦ getD_put B C x hx _

/-- `put` XORs the value in at byte `at`. -/
theorem put_words (m : Array S 221#usize) (pos : Std.Usize) (h0 : 0 < pos.val % 8)
    (hp : pos.val ≤ 1700) (v : Array S 3#usize) :
    lanes.put L m pos v ⦃ m' => ∀ k < K.width, ∀ x : Bytes, K.Holds v k x → ∀ q < 221,
      K.lane m'.val[q]! k = K.lane m.val[q]! k ^^^
        packF fun t ↦ if pos.val ≤ 8 * q + t then x.getD (8 * q + t - pos.val) 0 else 0 ⦄ := by
  unfold lanes.put
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  have hc : (UScalar.cast .U32 i1).val = pos.val % 8 := by
    rw [← hi1]; exact cast_u32 i1 (by omega)
  have b1 : i.val + (1#usize).val ≤ UScalar.max .Usize := by scalar_tac
  have b2 : i.val + (2#usize).val ≤ UScalar.max .Usize := by scalar_tac
  have b3 : i.val + (3#usize).val ≤ UScalar.max .Usize := by scalar_tac
  refine WP.spec_bind (UScalar.mul_spec (by scalar_tac)) fun n hn ↦ ?_
  have hn : n.val = 8 * (pos.val % 8) := by rw [hn, hc]; rfl
  have hN : (221#usize).val = 221 := rfl
  have hs : pos.val % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize hsv : pos.val % 8 = s at *
  have hpos : pos.val = 8 * i.val + s := by omega
  rw [index_eq _ _ (by omega)]
  simp (disch := simp) only [bind_ok, index_eq]
  refine WP.spec_bind (K.shl _ _ (by omega)) fun t2 h2 ↦ ?_
  refine WP.spec_bind (K.xor _ _) fun t3 h3 ↦ ?_
  rw [update_eq _ _ _ (by omega)]
  simp only [bind_ok]
  refine WP.spec_bind (UScalar.add_spec b1) fun i3 hi3 ↦ ?_
  have hi3 : i3.val = i.val + 1 := hi3
  rw [index_eq _ _ (by omega)]
  simp only [bind_ok]
  refine WP.spec_bind (Pₘ := fun i4 : Std.U32 ↦ i4.val = 8 * (8 - s)) ?_ fun i4 hi4 ↦ ?_
  · step as ⟨i4, hi4⟩
    omega
  refine WP.spec_bind (K.shr _ _ (by omega)) fun t5 h5 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by omega)) fun t7 h7 ↦ ?_
  refine WP.spec_bind (K.xor3 _ _ _) fun t8 h8 ↦ ?_
  rw [update_eq _ _ _ (by omega)]
  simp only [bind_ok]
  refine WP.spec_bind (UScalar.add_spec b2) fun i5 hi5 ↦ ?_
  have hi5 : i5.val = i.val + 2 := hi5
  rw [index_eq _ _ (by omega)]
  simp only [bind_ok]
  refine WP.spec_bind (K.shr _ _ (by omega)) fun t10 h10 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by omega)) fun t12 h12 ↦ ?_
  refine WP.spec_bind (K.xor3 _ _ _) fun t13 h13 ↦ ?_
  rw [update_eq _ _ _ (by omega)]
  simp only [bind_ok]
  refine WP.spec_bind (UScalar.add_spec b3) fun i6 hi6 ↦ ?_
  have hi6 : i6.val = i.val + 3 := hi6
  rw [index_eq _ _ (by omega)]
  simp only [bind_ok]
  refine WP.spec_bind (K.shr _ _ (by omega)) fun t15 h15 ↦ ?_
  refine WP.spec_bind (K.xor _ _) fun t16 h16 ↦ ?_
  rw [update_eq _ _ _ (by omega), WP.spec_ok]
  intro k hk x hx q hq
  obtain ⟨v0, v1, v2⟩ := hx.lanes
  have hl := hx.length
  have z : ∀ j, 20 ≤ j → x.getD j 0 = 0 := fun j hj ↦ List.getD_eq_default _ _ (by omega)
  have g : ∀ (w : Array S 221#usize) (a : Std.Usize) (b : S) (c : ℕ), a.val < 221 →
      (w.set a b).val[c]! = if c = a.val then b else w.val[c]! := fun w a b c ha ↦ by
    rw [Array.set_val_eq, getElem!_set _ _ _ _ (by simpa using ha)]
  have h2 := h2 k hk
  have h5 := h5 k hk
  have h7 := h7 k hk
  have h10 := h10 k hk
  have h12 := h12 k hk
  have h15 := h15 k hk
  simp only [UScalar.ofNatCore_val_eq, v0, v1, v2, hn, hi4, lane_shl _ _ _ hs,
    lane_shr _ _ _ (show 8 - s < 8 by omega)] at h2 h5 h7 h10 h12 h15
  rw [g _ _ _ _ (by omega), g _ _ _ _ (by omega), g _ _ _ _ (by omega), g _ _ _ _ (by omega)]
  by_cases e6 : q = i6.val
  · rw [ite_eq_left e6, h16 k hk, g _ _ _ _ (by omega), ite_eq_right (by omega),
      g _ _ _ _ (by omega), ite_eq_right (by omega), g _ _ _ _ (by omega),
      ite_eq_right (by omega), h15, e6]
    refine congrArg _ (packF_congr fun t ht ↦ ?_)
    by_cases h : s ≤ t
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), z _ (by omega)]
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      exact congrArg (x.getD · 0) (by omega)
  rw [ite_eq_right e6]
  by_cases e5 : q = i5.val
  · rw [ite_eq_left e5, h13 k hk, g _ _ _ _ (by omega), ite_eq_right (by omega),
      g _ _ _ _ (by omega), ite_eq_right (by omega), h10, h12, UInt64.xor_assoc, packF_xor, e5]
    refine congrArg _ (packF_congr fun t ht ↦ ?_)
    by_cases h : s ≤ t
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left (by omega), UInt8.zero_xor]
      exact congrArg (x.getD · 0) (by omega)
    · rw [ite_eq_left (by omega), ite_eq_right h, ite_eq_left (by omega), UInt8.xor_zero]
      exact congrArg (x.getD · 0) (by omega)
  rw [ite_eq_right e5]
  by_cases e3 : q = i3.val
  · rw [ite_eq_left e3, h8 k hk, g _ _ _ _ (by omega), ite_eq_right (by omega), h5, h7,
      UInt64.xor_assoc, packF_xor, e3]
    refine congrArg _ (packF_congr fun t ht ↦ ?_)
    by_cases h : s ≤ t
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left (by omega), UInt8.zero_xor]
      exact congrArg (x.getD · 0) (by omega)
    · rw [ite_eq_left (by omega), ite_eq_right h, ite_eq_left (by omega), UInt8.xor_zero]
      exact congrArg (x.getD · 0) (by omega)
  rw [ite_eq_right e3]
  by_cases e0 : q = i.val
  · rw [ite_eq_left e0, h3 k hk, h2, e0]
    refine congrArg _ (packF_congr fun t ht ↦ ?_)
    by_cases h : s ≤ t
    · rw [ite_eq_left h, ite_eq_left (by omega)]
      exact congrArg (x.getD · 0) (by omega)
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  rw [ite_eq_right e0, packF_congr (g := fun _ ↦ 0) fun t ht ↦ ?_, packF_zero, UInt64.xor_zero]
  by_cases h : pos.val ≤ 8 * q + t
  · rw [ite_eq_left h, z _ (by omega)]
  · rw [ite_eq_right h]

theorem put.spec (m : Array S 221#usize) (i : ℕ) (hi : i < 80) (pos : Std.Usize)
    (hp : pos.val = 42 + 20 * i) (v : Array S 3#usize) :
    lanes.put L m pos v ⦃ m' => ∀ k < K.width, ∀ (P : Bytes) (e' : ℕ) (ends : List Bytes)
      (x : Bytes),
      ends.length = i → Filled K m k P e' ends → K.Holds v k x →
      Filled K m' k P e' (ends ++ [x]) ⦄ := by
  refine WP.spec_mono (put_words K m pos (by omega) (by omega) v) fun m' hm' k hk P e' ends x he
    hf hx ↦ ?_
  rw [filled_iff] at hf ⊢
  obtain ⟨hl, hw⟩ := hf
  have hx20 := hx.length
  have e1 : List.replicate (20 * (80 - ends.length)) (0 : UInt8) =
      List.replicate 20 0 ++ List.replicate (20 * (80 - (ends ++ [x]).length)) 0 := by
    rw [List.replicate_append_replicate]
    congr 1
    simp only [List.length_append, List.length_singleton]
    omega
  have e2 : (ends ++ [x]).flatten = ends.flatten ++ x := by simp
  rw [e1] at hl hw
  rw [e2]
  generalize List.replicate (20 * (80 - (ends ++ [x]).length)) (0 : UInt8) = Z at *
  have hZ : Z.length = 20 * (79 - i) := by
    have := congrArg List.length e1
    simp only [List.length_append, List.length_replicate] at this
    omega
  have hB : (P ++ Spec.adrs Spec.WOTS_PK e' ++ ends.flatten).length = pos.val := by
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hl ⊢
    omega
  generalize P ++ Spec.adrs Spec.WOTS_PK e' = A at *
  constructor
  · rw [← hl]
    simp only [List.length_append, List.length_replicate, hx20]
    omega
  · intro q hq
    have h := lane_put (A ++ ends.flatten) (Z ++ [0x01] ++ List.replicate 124 0 ++ [0x80]) x hx20 q
    rw [hB] at h
    simp only [List.append_assoc] at h hw ⊢
    rw [hm' k hk x hx q hq, hw q hq, h]

end libxmss.Proofs
