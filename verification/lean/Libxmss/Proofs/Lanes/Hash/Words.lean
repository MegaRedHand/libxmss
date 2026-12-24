import Libxmss.Proofs.Hash
import Libxmss.Proofs.Lanes.Lawful

/-! # Words as eight bytes

`pack` makes a word from its little-endian bytes. The shifts by whole bytes and the xors of the
engine move and add those bytes, so a word built with them is again a `pack`. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Keccak libxmss.Proofs.Hash

namespace libxmss.Proofs

/-- The word whose little-endian bytes are `b0` to `b7`. -/
def pack (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  littleEndianLane [b0, b1, b2, b3, b4, b5, b6, b7] 0

/-- The word whose byte `k` is `f k`. -/
def packF (f : ℕ → UInt8) : UInt64 := pack (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)

theorem packF_bit (f : ℕ → UInt8) (t : ℕ) (ht : t < 64) :
    (packF f).toBitVec.getLsbD t = (f (t / 8)).toBitVec.getLsbD (t % 8) := by
  rw [packF, pack, littleEndianLane_bit _ _ _ ht, Nat.mul_zero, Nat.zero_add]
  have : t / 8 < 8 := by omega
  generalize t / 8 = q at *
  interval_cases q <;> rfl

/-- Bit `t` of a lane shifted right by `n` is its bit `n + t`. -/
theorem shr_bit (x : UInt64) (n t : ℕ) (hn : n < 64) :
    (x >>> n.toUInt64).toBitVec.getLsbD t = x.toBitVec.getLsbD (n + t) := by
  have h : n % 18446744073709551616 % 64 = n := by omega
  simp [h]

/-- A left shift by `n` bytes. -/
theorem packF_shl (f : ℕ → UInt8) (n : ℕ) (hn : n < 8) :
    packF f <<< (8 * n).toUInt64 = packF fun k ↦ if n ≤ k then f (k - n) else 0 := by
  refine uint64_ext fun t ht ↦ ?_
  rw [shl_bit _ _ _ (by omega) ht, packF_bit _ t ht]
  by_cases h : n ≤ t / 8
  · rw [packF_bit _ _ (by omega), ite_eq_left h, decide_eq_true (by omega), Bool.true_and,
      show (t - 8 * n) / 8 = t / 8 - n by omega, show (t - 8 * n) % 8 = t % 8 by omega]
  · rw [ite_eq_right h, decide_eq_false (by omega), Bool.false_and]
    exact (BitVec.getLsbD_zero ..).symm

/-- A right shift by `n` bytes. -/
theorem packF_shr (f : ℕ → UInt8) (n : ℕ) (hn : n < 8) :
    packF f >>> (8 * n).toUInt64 = packF fun k ↦ if n + k < 8 then f (n + k) else 0 := by
  refine uint64_ext fun t ht ↦ ?_
  rw [shr_bit _ _ _ (by omega), packF_bit _ t ht]
  by_cases h : n + t / 8 < 8
  · rw [packF_bit _ _ (by omega), ite_eq_left h,
      show (8 * n + t) / 8 = n + t / 8 by omega, show (8 * n + t) % 8 = t % 8 by omega]
  · rw [ite_eq_right h, BitVec.getLsbD_of_ge _ _ (by omega)]
    exact (BitVec.getLsbD_zero ..).symm

theorem packF_xor (f g : ℕ → UInt8) : packF f ^^^ packF g = packF fun k ↦ f k ^^^ g k := by
  refine uint64_ext fun t ht ↦ ?_
  rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor, packF_bit _ t ht, packF_bit _ t ht,
    packF_bit _ t ht]
  exact (BitVec.getLsbD_xor ..).symm

theorem packF_or (f g : ℕ → UInt8) : packF f ||| packF g = packF fun k ↦ f k ||| g k := by
  refine uint64_ext fun t ht ↦ ?_
  rw [UInt64.toBitVec_or, BitVec.getLsbD_or, packF_bit _ t ht, packF_bit _ t ht,
    packF_bit _ t ht]
  exact (BitVec.getLsbD_or ..).symm

section Pack

variable (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : UInt8)

/-- Any eight bytes are a function's values. -/
private theorem pack_eq :
    pack b0 b1 b2 b3 b4 b5 b6 b7 = packF ([b0, b1, b2, b3, b4, b5, b6, b7].getD · 0) := rfl

theorem pack_xor : pack a0 a1 a2 a3 a4 a5 a6 a7 ^^^ pack b0 b1 b2 b3 b4 b5 b6 b7 =
    pack (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3) (a4 ^^^ b4)
      (a5 ^^^ b5) (a6 ^^^ b6) (a7 ^^^ b7) := by
  rw [pack_eq, pack_eq, packF_xor]; rfl

theorem pack_or : pack a0 a1 a2 a3 a4 a5 a6 a7 ||| pack b0 b1 b2 b3 b4 b5 b6 b7 =
    pack (a0 ||| b0) (a1 ||| b1) (a2 ||| b2) (a3 ||| b3) (a4 ||| b4)
      (a5 ||| b5) (a6 ||| b6) (a7 ||| b7) := by
  rw [pack_eq, pack_eq, packF_or]; rfl

theorem pack_shl16 : pack b0 b1 b2 b3 b4 b5 b6 b7 <<< (16 : ℕ).toUInt64 =
    pack 0 0 b0 b1 b2 b3 b4 b5 := by
  rw [pack_eq]; exact packF_shl _ 2 (by decide)

theorem pack_shr16 : pack b0 b1 b2 b3 b4 b5 b6 b7 >>> (16 : ℕ).toUInt64 =
    pack b2 b3 b4 b5 b6 b7 0 0 := by
  rw [pack_eq]; exact packF_shr _ 2 (by decide)

theorem pack_shl32 : pack b0 b1 b2 b3 b4 b5 b6 b7 <<< (32 : ℕ).toUInt64 =
    pack 0 0 0 0 b0 b1 b2 b3 := by
  rw [pack_eq]; exact packF_shl _ 4 (by decide)

theorem pack_shr32 : pack b0 b1 b2 b3 b4 b5 b6 b7 >>> (32 : ℕ).toUInt64 =
    pack b4 b5 b6 b7 0 0 0 0 := by
  rw [pack_eq]; exact packF_shr _ 4 (by decide)

theorem pack_shl48 : pack b0 b1 b2 b3 b4 b5 b6 b7 <<< (48 : ℕ).toUInt64 =
    pack 0 0 0 0 0 0 b0 b1 := by
  rw [pack_eq]; exact packF_shl _ 6 (by decide)

theorem pack_shr48 : pack b0 b1 b2 b3 b4 b5 b6 b7 >>> (48 : ℕ).toUInt64 =
    pack b6 b7 0 0 0 0 0 0 := by
  rw [pack_eq]; exact packF_shr _ 6 (by decide)

/-- A lane of a byte string is the `pack` of its bytes. -/
theorem littleEndianLane_eq (l : Bytes) (i : ℕ) :
    littleEndianLane l i = packF fun k ↦ l.getD (8 * i + k) 0 := rfl

theorem packF_wordBytes (f : ℕ → UInt8) : wordBytes (packF f) = (List.range 8).map f := by
  refine List.map_congr_left fun k hk ↦ ?_
  have hk : k < 8 := by simpa using hk
  refine UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun t ht ↦ ?_)
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, decide_eq_true ht, Bool.true_and,
    shr_bit _ _ _ (by omega), packF_bit _ _ (by omega), show (8 * k + t) / 8 = k by omega,
    show (8 * k + t) % 8 = t by omega]

theorem pack_wordBytes :
    wordBytes (pack b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rw [pack_eq, packF_wordBytes]; rfl

/-- A word is the `pack` of its bytes. -/
theorem pack_of_word (w : UInt64) : w = packF fun k ↦ (w >>> (8 * k).toUInt64).toUInt8 := by
  refine uint64_ext fun t ht ↦ ?_
  rw [packF_bit _ t ht, UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth,
    decide_eq_true (by omega), Bool.true_and, shr_bit _ _ _ (by omega), Nat.div_add_mod]

theorem exists_pack (w : UInt64) : ∃ b0 b1 b2 b3 b4 b5 b6 b7, w = pack b0 b1 b2 b3 b4 b5 b6 b7 :=
  ⟨_, _, _, _, _, _, _, _, pack_of_word w⟩

theorem wordBytes_injective : Function.Injective wordBytes := fun x y h ↦ by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ := exists_pack x
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, rfl⟩ := exists_pack y
  rw [pack_wordBytes, pack_wordBytes] at h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- A word below `2^32` has zeros in its upper half. -/
theorem packF_lt (f : ℕ → UInt8) :
    (packF f).toNat < 2 ^ 32 ↔ ∀ k, 4 ≤ k → k < 8 → f k = 0 := by
  constructor
  · intro h k h4 h8
    refine UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun t ht ↦ ?_)
    have := packF_bit f (8 * k + t) (by omega)
    rw [show (8 * k + t) / 8 = k by omega, show (8 * k + t) % 8 = t by omega] at this
    rw [← this, BitVec.getLsbD, UInt64.toNat_toBitVec, Nat.testBit_lt_two_pow
      (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact (BitVec.getLsbD_zero ..).symm
  · intro h
    refine Nat.lt_pow_two_of_testBit _ fun t ht ↦ ?_
    rw [← UInt64.toNat_toBitVec]
    change (packF f).toBitVec.getLsbD t = false
    by_cases h64 : t < 64
    · rw [packF_bit _ _ h64, h _ (by omega) (by omega)]
      exact BitVec.getLsbD_zero ..
    · exact BitVec.getLsbD_of_ge _ _ (by omega)

end Pack

/-! ### Rust's conversions -/

/-- Little-endian bytes, read as a number of `w` bits and widened to a word. -/
theorem fromLEBytes_eq {w : ℕ} (l : List (BitVec 8)) (h : 8 * l.length = w) (hw : w ≤ 64) :
    (⟨((BitVec.fromLEBytes l).cast h).setWidth 64⟩ : UInt64) =
      littleEndianLane (l.map UInt8.ofBitVec) 0 := by
  subst h
  refine uint64_ext fun t ht ↦ ?_
  rw [littleEndianLane_bit _ _ _ ht, Nat.mul_zero, Nat.zero_add]
  change (((BitVec.fromLEBytes l).cast rfl).setWidth 64).getLsbD t = _
  rw [BitVec.getLsbD_setWidth, decide_eq_true ht, Bool.true_and]
  by_cases hl : t < 8 * l.length
  · have hq : t / 8 < l.length := by omega
    rw [BitVec.getLsbD_eq_getElem hl, BitVec.getElem_cast, BitVec.fromLEBytes_getElem _ _ hl,
      List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_map]
    rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]
    exact (BitVec.getLsbD_zero ..).symm

theorem bytes_eq_map (l : List Std.U8) : bytes l = (l.map U8.bv).map UInt8.ofBitVec := by
  simp [bytes, byte]

theorem u64_from_le_bytes (a : Array Std.U8 8#usize) :
    word (core.num.U64.from_le_bytes a) = littleEndianLane (bytes a.val) 0 := by
  rw [bytes_eq_map, ← fromLEBytes_eq (w := 64) _ (by simp) le_rfl, BitVec.setWidth_eq]
  rfl

theorem u32_from_le_bytes (a : Array Std.U8 4#usize) :
    word (UScalar.cast .U64 (core.num.U32.from_le_bytes a)) = littleEndianLane (bytes a.val) 0 := by
  rw [bytes_eq_map, ← fromLEBytes_eq (w := 32) _ (by simp) (by decide)]
  rfl

theorem u32_from_be_bytes (a : Array Std.U8 4#usize) :
    word (UScalar.cast .U64 (core.num.U32.from_be_bytes a)) =
      littleEndianLane (bytes a.val).reverse 0 := by
  rw [bytes_eq_map, ← List.map_reverse, ← fromLEBytes_eq (w := 32) _ (by simp) (by decide)]
  rfl

/-- The bytes of a number of `w` bits. -/
theorem toLEBytes_eq {w : ℕ} (x : BitVec w) (n : ℕ) (hw : w = 8 * n) :
    x.toLEBytes.map UInt8.ofBitVec =
      (List.range n).map fun k ↦ UInt8.ofBitVec ((x >>> (8 * k)).setWidth 8) := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 ↦ ?_
  have hi : i < n := by simpa using h2
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  refine congrArg _ (BitVec.eq_of_getLsbD_eq fun t ht ↦ ?_)
  rw [BitVec.getLsbD_setWidth, decide_eq_true ht, Bool.true_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_eq_getElem ht, BitVec.getElem_toLEBytes_eq_getElem _ _ _ _ ht (by omega),
    BitVec.getLsbD_eq_getElem]

/-- A Rust byte string given by bit vectors. -/
private theorem bytes_map_mk (l : List (BitVec 8)) :
    bytes (l.map (@UScalar.mk .U8)) = l.map UInt8.ofBitVec := by
  rw [bytes, List.map_map]; rfl

/-- A byte of a shifted bit vector is a byte of the shifted word. -/
private theorem byte_shr (x : BitVec 64) (k : ℕ) (hk : k < 8) :
    UInt8.ofBitVec ((x >>> (8 * k)).setWidth 8) =
      ((⟨x⟩ : UInt64) >>> (8 * k).toUInt64).toUInt8 := by
  rw [← shiftRight_eq _ _ (by omega)]
  exact UInt8.eq_of_toBitVec_eq (UInt64.toBitVec_toUInt8 _).symm

theorem u64_to_le_bytes (x : Std.U64) :
    bytes (core.num.U64.to_le_bytes x).val = wordBytes (word x) := by
  have h : (core.num.U64.to_le_bytes x).val = x.bv.toLEBytes.map (@UScalar.mk .U8) := by
    simp only [core.num.U64.to_le_bytes, Array.from_val, UScalarTy.U8_numBits_eq]
  rw [h, bytes_map_mk, toLEBytes_eq (w := 64) x.bv 8 rfl, wordBytes]
  exact List.map_congr_left fun k hk ↦ byte_shr _ _ (by simpa using hk)

theorem u32_to_le_bytes (x : Std.U64) :
    bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 x)).val = (wordBytes (word x)).take 4 := by
  have h : (core.num.U32.to_le_bytes (UScalar.cast .U32 x)).val =
      (x.bv.setWidth 32).toLEBytes.map (@UScalar.mk .U8) := by
    simp only [core.num.U32.to_le_bytes, Array.from_val, UScalarTy.U8_numBits_eq]
    rfl
  rw [h, bytes_map_mk, toLEBytes_eq (w := 32) _ 4 rfl, wordBytes, ← List.map_take,
    List.take_range]
  refine List.map_congr_left fun k hk ↦ ?_
  have hk : k < 4 := by simpa using hk
  rw [word, ← byte_shr _ _ (by omega)]
  refine congrArg _ (BitVec.eq_of_getLsbD_eq fun t ht ↦ ?_)
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  rw [decide_eq_true (by omega : 8 * k + t < 32), Bool.true_and]

end libxmss.Proofs
