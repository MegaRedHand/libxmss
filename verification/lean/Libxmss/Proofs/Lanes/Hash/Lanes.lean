import Libxmss.Proofs.Lanes.Hash.Blocks

/-! # Byte strings lane by lane

A value, a leaf's message and the chain secrets are byte strings. Here a string is given by its
lanes, `littleEndianLane l i` being the bytes `8 i` to `8 i + 7` of `l`. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Keccak libxmss.Proofs.Hash

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

theorem packF_congr {f g : ℕ → UInt8} (h : ∀ k < 8, f k = g k) : packF f = packF g := by
  simp only [packF, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem packF_zero : packF (fun _ ↦ 0) = 0 :=
  show pack 0 0 0 0 0 0 0 0 = 0 by decide

/-- Strings with the same bytes at a lane have the same lane there. -/
theorem lane_congr {l l' : Bytes} {i j : ℕ}
    (h : ∀ t < 8, l.getD (8 * i + t) 0 = l'.getD (8 * j + t) 0) :
    littleEndianLane l i = littleEndianLane l' j := by
  rw [littleEndianLane_eq, littleEndianLane_eq]; exact packF_congr h

theorem lane_wordBytes (l : Bytes) (i t : ℕ) (ht : t < 8) :
    (wordBytes (littleEndianLane l i)).getD t 0 = l.getD (8 * i + t) 0 := by
  rw [littleEndianLane_eq, packF_wordBytes, List.getD_eq_getElem _ _ (by simpa using ht),
    List.getElem_map, List.getElem_range]

theorem flatMap_words_length (f : ℕ → UInt64) (n : ℕ) :
    ((List.range n).flatMap fun i ↦ wordBytes (f i)).length = 8 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, wordBytes]; omega

theorem flatMap_words_getD (f : ℕ → UInt64) (n i t : ℕ) (hi : i < n) (ht : t < 8) :
    ((List.range n).flatMap fun i ↦ wordBytes (f i)).getD (8 * i + t) 0 =
      (wordBytes (f i)).getD t 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases h : i < n
    · rw [List.getD_append _ _ _ _ (by rw [flatMap_words_length]; omega), ih h]
    · obtain rfl : i = n := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [flatMap_words_length]; omega),
        flatMap_words_length, Nat.add_sub_cancel_left]

/-- The bytes of `n` words are `l` exactly if the words are the lanes of `l`. -/
theorem flatMap_words (f : ℕ → UInt64) (n : ℕ) (l : Bytes) :
    ((List.range n).flatMap fun i ↦ wordBytes (f i)) = l ↔
      l.length = 8 * n ∧ ∀ i < n, f i = littleEndianLane l i := by
  constructor
  · rintro rfl
    refine ⟨flatMap_words_length f n, fun i hi ↦ ?_⟩
    rw [littleEndianLane_eq, pack_of_word (f i)]
    refine packF_congr fun t ht ↦ ?_
    rw [flatMap_words_getD _ _ _ _ hi ht, wordBytes,
      List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, List.getElem_range]
  · rintro ⟨hl, h⟩
    refine List.ext_getElem (by rw [flatMap_words_length, hl]) fun j h1 h2 ↦ ?_
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, ← Nat.div_add_mod j 8,
      flatMap_words_getD _ _ _ _ (by omega) (by omega), h _ (by omega),
      lane_wordBytes _ _ _ (by omega)]

/-- The lanes of a value. -/
theorem Lawful.Holds.lanes {v : Array S 3#usize} {k : ℕ} {x : Bytes} (h : K.Holds v k x) :
    K.lane v.val[0]! k = littleEndianLane x 0 ∧ K.lane v.val[1]! k = littleEndianLane x 1 ∧
      K.lane v.val[2]! k = littleEndianLane x 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, h0, h1, h2⟩ :=
    value_bytes h
  exact ⟨h0, h1, h2⟩

/-- Words that are the lanes of 20 bytes hold them. -/
theorem value_of_lanes (x : Bytes) (hx : x.length = 20) :
    x = valueBytes (littleEndianLane x 0) (littleEndianLane x 1) (littleEndianLane x 2) ∧
      (littleEndianLane x 2).toNat < 2 ^ 32 := by
  match x, hx with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19], _ =>
    exact value_pack ..

/-- The words of a value put `n` bytes further, in the four words that they reach. -/
theorem lane_shl (x : Bytes) (i n : ℕ) (hn : n < 8) :
    littleEndianLane x i <<< (8 * n).toUInt64 =
      packF fun t ↦ if n ≤ t then x.getD (8 * i + (t - n)) 0 else 0 := by
  rw [littleEndianLane_eq]; exact packF_shl _ n hn

theorem lane_shr (x : Bytes) (i n : ℕ) (hn : n < 8) :
    littleEndianLane x i >>> (8 * n).toUInt64 =
      packF fun t ↦ if n + t < 8 then x.getD (8 * i + (n + t)) 0 else 0 := by
  rw [littleEndianLane_eq]; exact packF_shr _ n hn

end libxmss.Proofs
