import Libxmss.Proofs.Lanes.Hash.Leaf

/-! # The message of a leaf without chain ends -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Keccak libxmss.Proofs.Hash

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- The bytes of the message without chain ends. -/
theorem getD_empty (H : Bytes) (hH : H.length = 42) (j : ℕ) :
    (H ++ (List.replicate 1600 (0 : UInt8) ++ ([0x01] ++ (List.replicate 124 0 ++ [0x80])))).getD j
      0 = if j < 42 then H.getD j 0 else if j = 1642 then 1 else if j = 1767 then 0x80 else 0 := by
  have hr : ∀ n j, (List.replicate n (0 : UInt8)).getD j 0 = 0 := fun n j ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  have r1 := hr 1600
  have r2 := hr 124
  have l1 : (List.replicate 1600 (0 : UInt8)).length = 1600 := List.length_replicate
  have l2 : (List.replicate 124 (0 : UInt8)).length = 124 := List.length_replicate
  generalize List.replicate 1600 (0 : UInt8) = Z1 at *
  generalize List.replicate 124 (0 : UInt8) = Z2 at *
  have l3 : ([0x01] : Bytes).length = 1 := rfl
  split_ifs with h1 h2 h3
  · exact List.getD_append _ _ _ _ (by omega)
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
      List.getD_append _ _ _ _ (by omega), h2, hH, l1]
    rfl
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
      List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
      h3, hH, l1, l2, l3]
    rfl
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    by_cases h4 : j - H.length < Z1.length
    · rw [List.getD_append _ _ _ _ h4, r1]
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      by_cases h5 : j - H.length - Z1.length - ([0x01] : Bytes).length < Z2.length
      · rw [List.getD_append _ _ _ _ h5, r2]
      · exact List.getD_eq_default _ _ (by
          rw [List.length_append, l2, List.length_singleton]; omega)

private theorem field_zero : field 0 = pack 0 0 0 0 0 0 0 0 := rfl

attribute [local irreducible] pack

theorem leaf_message.spec (p : Array S 3#usize) (e : S) :
    lanes.leaf_message L p e ⦃ m => ∀ k < K.width, ∀ (P : Bytes) (e' : ℕ), e' < 2 ^ 32 →
      K.Holds p k P → K.lane e k = field e' → Filled K m k P e' [] ⦄ := by
  unfold lanes.leaf_message
  have g : ∀ (w : Array S 221#usize) (a : Std.Usize) (b : S) (c : ℕ), a.val < 221 →
      (w.set a b).val[c]! = if c = a.val then b else w.val[c]! := fun w a b c ha ↦ by
    rw [Array.set_val_eq, getElem!_set _ _ _ _ (by simpa using ha)]
  refine WP.spec_bind (K.splat _) fun zero hzero ↦ ?_
  refine WP.spec_bind (prefix.spec K _ _ _ _ _) fun head hhead ↦ ?_
  simp (disch := simp) only [bind_ok, index_eq, update_eq, LAST_eq]
  refine WP.spec_bind (one_shl _ 2 (by simp) (by decide)) fun c hc ↦ ?_
  refine WP.spec_bind (K.splat _) fun t6 h6 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t7 h7 ↦ ?_
  rw [WP.spec_ok]
  intro k hk P e' _ hP he
  have hlen := hP.length
  rw [filled_iff]
  have hH : (P ++ Spec.adrs Spec.WOTS_PK e').length = 42 := by
    rw [List.length_append, hlen, adrs_length]
  simp only [List.flatten_nil, List.append_nil, List.length_nil, Nat.sub_zero, List.append_assoc]
  rw [← List.append_assoc P]
  refine ⟨by simp only [List.length_append, List.length_replicate, List.length_singleton,
    adrs_length, hlen], fun q hq ↦ ?_⟩
  rw [littleEndianLane_eq, packF_congr fun t _ ↦ getD_empty _ hH _]
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := hhead k hk
  have hz := (hzero k hk).trans word_zero
  simp only [UScalar.ofNatCore_val_eq] at u0 u1 u2 u3 u4 u5 ⊢
  rw [g _ _ _ _ (by decide), g _ _ _ _ (by decide), g _ _ _ _ (by decide),
    g _ _ _ _ (by decide), g _ _ _ _ (by decide), g _ _ _ _ (by decide),
    g _ _ _ _ (by decide), g _ _ _ _ (by decide)]
  simp only [UScalar.ofNatCore_val_eq]
  by_cases q220 : q = 220
  · subst q220
    exact ((h7 k hk).trans word_last).trans rfl
  by_cases q205 : q = 205
  · subst q205
    exact ((h6 k hk).trans hc).trans rfl
  rw [ite_eq_right q220, ite_eq_right q205]
  by_cases h6 : q < 6
  · obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
      a19, rfl, l0, l1, l2⟩ := value_bytes hP
    obtain ⟨e0, e1, e2, e3, he', fe⟩ := field_eq e'
    have hkind : byte hash.WOTS_PK = 1 := by rw [hash.WOTS_PK]; rfl
    rw [Spec.adrs, he']
    simp only [l0, l1, l2, hz, he, fe, hkind, field_zero, pack_xor, pack_shl16,
      pack_shr16, pack_shl48, UInt8.xor_zero, UInt8.zero_xor] at u0 u1 u2 u3 u4 u5
    interval_cases q
    · exact u0.trans rfl
    · exact u1.trans rfl
    · exact u2.trans rfl
    · exact u3.trans rfl
    · exact u4.trans rfl
    · exact u5.trans rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      Array.repeat_val, getElem!_pos _ q (by rw [List.length_replicate]; exact hq),
      List.getElem_replicate, hz]
    refine Eq.symm ((packF_congr (g := fun _ ↦ 0) fun t ht ↦ ?_).trans rfl)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

end libxmss.Proofs
