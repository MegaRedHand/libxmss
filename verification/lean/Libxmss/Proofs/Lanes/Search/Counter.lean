import Libxmss.Proofs.Lanes.Search.Words

/-! # The randomizer as a number

`Counter` holds a randomizer as three big-endian numbers. `plus` adds to it modulo `2^160`. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Keccak

namespace libxmss.Proofs.Search

open Hash Wots

/-- The number that a counter holds. -/
def counterNat (n : lanes.Counter) : ℕ :=
  (n.high.val * 256 ^ 8 + n.middle.val) * 256 ^ 8 + n.low.val

theorem toNat_append' (a b : Bytes) :
    Spec.toNat (a ++ b) = Spec.toNat a * 256 ^ b.length + Spec.toNat b := by
  induction b using List.reverseRecOn with
  | nil => simp [Spec.toNat]
  | append_singleton b x ih =>
    rw [← List.append_assoc, toNat_append, ih, toNat_append, List.length_append,
      List.length_singleton, pow_succ]
    ring

/-- A new counter holds the randomizer's number. -/
theorem Counter.new.spec (r : Array Std.U8 20#usize) :
    lanes.Counter.new r ⦃ n => counterNat n = Spec.toNat (bytes r.val) ⦄ := by
  rw [lanes.Counter.new]
  simp only [lift, bind_ok]
  iterate 20 refine WP.spec_bind (Array.index_usize_spec _ _ (by simp)) fun _ h ↦ ?_; subst h
  rw [WP.spec_ok, counterNat]
  simp only [SignVerify.from_be_bytes.spec, u64_from_be_bytes.spec, Array.make_val]
  have h : r.val = r.val.take 4 ++ ((r.val.drop 4).take 8 ++ (r.val.drop 12).take 8) := by
    refine List.ext_getElem (by simp) fun k h1 h2 ↦ ?_
    have hk : k < 20 := by simpa using h1
    interval_cases k <;> simp
  have h4 : ∀ (k n : ℕ), k + n ≤ 20 →
      (r.val.drop k).take n = (List.range n).map fun i ↦ r.val[k + i]! := fun k n h ↦ by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
    have hi : i < n := by simpa using h2
    rw [List.getElem_map, List.getElem_range, getElem!_pos r.val (k + i) (by simp; omega)]
    simp
  conv_rhs => rw [h, bytes_append, bytes_append, toNat_append', toNat_append']
  have h0 := h4 0 4 (by decide)
  rw [List.drop_zero] at h0
  rw [h0, h4 4 8 (by decide), h4 12 8 (by decide)]
  simp [List.range_succ]
  ring

/-- The carries of the three-word addition. -/
theorem carry_arith (h m l c l' m' h' b1 b2 : ℕ) (hc : c < 2 ^ 64)
    (hl : l < 2 ^ 64) (hm : m < 2 ^ 64)
    (hl' : l' = (l + c) % 2 ^ 64) (hb1 : b1 = if l' < c then 1 else 0)
    (hm' : m' = (m + b1) % 2 ^ 64) (hb2 : b2 = if l' < c ∧ m' = 0 then 1 else 0)
    (hh' : h' = (h + b2) % 2 ^ 32) :
    ((h * 256 ^ 8 + m) * 256 ^ 8 + l + c) % 2 ^ 160 = (h' * 256 ^ 8 + m') * 256 ^ 8 + l' := by
  split_ifs at hb1 hb2 <;> omega

/-- Three words, big-endian, are one number of 20 bytes. -/
theorem be_parts (h m l : ℕ) (hm : m < 256 ^ 8) (hl : l < 256 ^ 8) :
    be 20 ((h * 256 ^ 8 + m) * 256 ^ 8 + l) = be 4 h ++ (be 8 m ++ be 8 l) := by
  have key : ∀ (n a b : ℕ), b < 256 ^ 8 → be (n + 8) (a * 256 ^ 8 + b) = be n a ++ be 8 b := by
    intro n a b hb
    rw [be_add, ← be_mod 8 (a * 256 ^ 8 + b), Nat.mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt hb,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hb, Nat.add_zero]
  rw [show 20 = (4 + 8) + 8 from rfl, key _ _ _ hl, key _ _ _ hm, List.append_assoc]

/-- `plus` adds modulo `2^160` and writes the result as words. -/
theorem plus.spec (n : lanes.Counter) (c : Std.U64) :
    lanes.Counter.plus n c ⦃ w =>
      Holds w (Spec.be 20 ((counterNat n + c.val) % 2 ^ 160)) ⦄ := by
  rw [lanes.Counter.plus]
  simp only [lift, bind_ok]
  have hl : (core.num.U64.wrapping_add n.low c).val = (n.low.val + c.val) % 2 ^ 64 := by
    simp [U64.size, U64.numBits]
  generalize core.num.U64.wrapping_add n.low c = low at hl ⊢
  have hm : (core.num.U64.wrapping_add n.middle (UScalar.cast_fromBool .U64 (low < c))).val =
      (n.middle.val + (decide (low < c)).toNat) % 2 ^ 64 := by
    simp [U64.size, U64.numBits]
  generalize core.num.U64.wrapping_add n.middle _ = middle at hm ⊢
  refine WP.spec_bind (Pₘ := fun b : Bool ↦ b = decide (low < c ∧ middle.val = 0)) ?_
    fun carry hcarry ↦ ?_
  · by_cases h : low < c <;> simp [h, UScalar.eq_equiv]
  have hh : (core.num.U32.wrapping_add n.high (UScalar.cast_fromBool .U32 carry)).val =
      (n.high.val + carry.toNat) % 2 ^ 32 := by
    simp [U32.size, U32.numBits]
  generalize core.num.U32.wrapping_add n.high _ = high at hh ⊢
  have ham := swap_u64.spec middle
  have hal := swap_u64.spec low
  generalize core.num.U64.from_be_bytes (core.num.U64.to_le_bytes middle) = m at ham ⊢
  generalize core.num.U64.from_be_bytes (core.num.U64.to_le_bytes low) = l at hal ⊢
  refine WP.spec_bind (swap.spec high) fun s hs ↦ ?_
  refine WP.spec_bind (shl32.spec m) fun i3 h3 ↦ ?_
  refine WP.spec_bind (shr32.spec m) fun i5 h5 ↦ ?_
  refine WP.spec_bind (shl32.spec l) fun i6 h6 ↦ ?_
  refine WP.spec_bind (shr32.spec l) fun i8 h8 ↦ ?_
  have hs := (congrArg wordBytes hs).trans (wordBytes_field _)
  rw [ham] at h3 h5
  rw [hal] at h6 h8
  have hlt : low < c ↔ low.val < c.val := UScalar.lt_equiv ..
  have a1 : c.val < 2 ^ 64 := by scalar_tac
  have a2 : n.low.val < 2 ^ 64 := by scalar_tac
  have a3 : n.middle.val < 2 ^ 64 := by scalar_tac
  have a4 : (decide (low < c)).toNat = if low.val < c.val then 1 else 0 := by
    by_cases h : low.val < c.val <;> simp [hlt, h]
  have a5 : carry.toNat = if low.val < c.val ∧ middle.val = 0 then 1 else 0 := by
    rw [hcarry]; by_cases h : low.val < c.val ∧ middle.val = 0 <;> simp [hlt, h]
  have hlow : low.val < 256 ^ 8 := by scalar_tac
  have hmid : middle.val < 256 ^ 8 := by scalar_tac
  have hsum := carry_arith _ _ _ _ _ _ _ _ _ a1 a2 a3 hl a4 hm a5 hh
  have hsum : (counterNat n + c.val) % 2 ^ 160 = _ := hsum
  have e1 : wordBytes (word (s ||| i3)) = be 4 high.val ++ (be 8 middle.val).take 4 := by
    rw [word_or]; exact wordBytes_or_halves (by simp) (by simp) hs h3
  have e2 : wordBytes (word (i5 ||| i6)) = (be 8 middle.val).drop 4 ++ (be 8 low.val).take 4 := by
    rw [word_or]; exact wordBytes_or_halves (by simp) (by simp) h5 h6
  rw [WP.spec_ok, hsum, be_parts _ _ _ hmid hlow]
  refine ⟨?_, toNat_lt_of_wordBytes (by simp) h8⟩
  simp only [valueBytes, Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ]
  rw [e1, e2, h8, List.take_left' (by simp)]
  generalize be 8 middle.val = a
  generalize be 8 low.val = b
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop,
    ← List.append_assoc (List.take 4 a), List.take_append_drop]

end libxmss.Proofs.Search
