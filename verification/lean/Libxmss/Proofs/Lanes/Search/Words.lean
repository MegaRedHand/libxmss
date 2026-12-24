import Libxmss.Proofs.Lanes.Hash
import Libxmss.Proofs.Wots.Bytes
import Libxmss.Proofs.Verify.Bytes

/-! # The bytes of words

Shifts by 32 bits, conversions and reads of words, in terms of `Keccak.wordBytes`. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Keccak

namespace libxmss.Proofs.Search

open Hash Wots

@[simp] theorem wordBytes_length (x : UInt64) : (wordBytes x).length = 8 := by simp [wordBytes]

theorem wordBytes_getElem (x : UInt64) (k : ℕ) (h : k < (wordBytes x).length) :
    (wordBytes x)[k] = (x >>> (8 * k).toUInt64).toUInt8 := by simp [wordBytes]

/-- Bit `t` of byte `k` of a word is its bit `8 k + t`. -/
theorem wordBytes_bit (x : UInt64) (k t : ℕ) (h : k < (wordBytes x).length) (ht : t < 8) :
    (wordBytes x)[k].toBitVec.getLsbD t = x.toBitVec.getLsbD (8 * k + t) := by
  have hk : k < 8 := by simpa using h
  have hm : 8 * k % 18446744073709551616 % 64 = 8 * k := by omega
  rw [wordBytes_getElem, UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, decide_eq_true ht,
    Bool.true_and]
  simp [hm]

theorem byte_ext {x y : UInt8} (h : ∀ t < 8, x.toBitVec.getLsbD t = y.toBitVec.getLsbD t) : x = y :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun t ht ↦ h t ht)

theorem wordBytes_injective : Function.Injective wordBytes := fun x y h ↦ by
  refine uint64_ext fun t ht ↦ ?_
  have hx := wordBytes_bit x (t / 8) (t % 8) (by simp; omega) (by omega)
  have hy := wordBytes_bit y (t / 8) (t % 8) (by simp; omega) (by omega)
  rw [show 8 * (t / 8) + t % 8 = t by omega] at hx hy
  rw [← hx, ← hy]
  simp only [h]

theorem wordBytes_or (x y : UInt64) :
    wordBytes (x ||| y) = List.zipWith (· ||| ·) (wordBytes x) (wordBytes y) := by
  refine List.ext_getElem (by simp) fun k h1 h2 ↦ byte_ext fun t ht ↦ ?_
  have hk : k < 8 := by simpa using h1
  rw [wordBytes_bit _ _ _ _ ht, List.getElem_zipWith, UInt8.toBitVec_or, UInt64.toBitVec_or,
    BitVec.getLsbD_or, BitVec.getLsbD_or, wordBytes_bit _ _ _ _ ht, wordBytes_bit _ _ _ _ ht]

theorem wordBytes_xor (x y : UInt64) :
    wordBytes (x ^^^ y) = List.zipWith (· ^^^ ·) (wordBytes x) (wordBytes y) := by
  refine List.ext_getElem (by simp) fun k h1 h2 ↦ byte_ext fun t ht ↦ ?_
  have hk : k < 8 := by simpa using h1
  rw [wordBytes_bit _ _ _ _ ht, List.getElem_zipWith, UInt8.toBitVec_xor, UInt64.toBitVec_xor,
    BitVec.getLsbD_xor, BitVec.getLsbD_xor, wordBytes_bit _ _ _ _ ht, wordBytes_bit _ _ _ _ ht]

/-- Shifting left by 32 bits puts four zero bytes in front. -/
theorem wordBytes_shl (x : UInt64) :
    wordBytes (x <<< (32 : ℕ).toUInt64) = List.replicate 4 0 ++ (wordBytes x).take 4 := by
  refine List.ext_getElem (by simp) fun k h1 h2 ↦ byte_ext fun t ht ↦ ?_
  have hk : k < 8 := by simpa using h1
  rw [wordBytes_bit _ _ _ _ ht, shl_bit _ _ _ (by omega) (by omega), List.getElem_append]
  split
  · next h =>
    have h : k < 4 := by simpa using h
    rw [List.getElem_replicate, decide_eq_false (by omega), Bool.false_and]
    exact (BitVec.getLsbD_zero ..).symm
  · next h =>
    have h : 4 ≤ k := by simpa using h
    rw [List.getElem_take, wordBytes_bit _ _ _ _ ht, decide_eq_true (by omega), Bool.true_and,
      List.length_replicate]
    congr 1; omega

/-- Shifting right by 32 bits puts four zero bytes at the end. -/
theorem wordBytes_shr (x : UInt64) :
    wordBytes (x >>> (32 : ℕ).toUInt64) = (wordBytes x).drop 4 ++ List.replicate 4 0 := by
  refine List.ext_getElem (by simp) fun k h1 h2 ↦ byte_ext fun t ht ↦ ?_
  have hk : k < 8 := by simpa using h1
  have hs : (x >>> (32 : ℕ).toUInt64).toBitVec.getLsbD (8 * k + t) =
      x.toBitVec.getLsbD (32 + (8 * k + t)) := by simp
  rw [wordBytes_bit _ _ _ _ ht, hs, List.getElem_append]
  split
  · next h =>
    rw [List.getElem_drop, wordBytes_bit _ _ _ _ ht]
    congr 1; omega
  · next h =>
    have h : 4 ≤ k := by simpa using h
    rw [List.getElem_replicate, BitVec.getLsbD_of_ge _ _ (by omega)]
    exact (BitVec.getLsbD_zero ..).symm

/-- The bytes of a word are its number, little-endian. -/
theorem wordBytes_eq (x : UInt64) : wordBytes x = (be 8 x.toNat).reverse := by
  refine List.ext_getElem (by simp) fun k h1 h2 ↦ ?_
  have hk : k < 8 := by simpa using h1
  have hm : 8 * k % 18446744073709551616 % 64 = 8 * k := by omega
  rw [wordBytes_getElem]
  simp only [be, ← List.map_reverse, List.reverse_reverse, List.getElem_map, List.getElem_range]
  apply UInt8.toNat_inj.1
  simp [hm, Nat.shiftRight_eq_div_pow, pow_mul]

theorem word_or (x y : Std.U64) : word (x ||| y) = word x ||| word y := rfl

theorem word_toNat (x : Std.U64) : (word x).toNat = x.val := rfl

/-- A word below `2^32` has four zero bytes at the end. -/
theorem wordBytes_small (x : UInt64) (h : x.toNat < 2 ^ 32) :
    wordBytes x = (be 4 x.toNat).reverse ++ List.replicate 4 0 := by
  rw [wordBytes_eq]
  simp only [be, List.range_succ, List.range_zero, List.nil_append,
    List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil,
    List.cons_append, List.replicate, pow_zero, Nat.div_one]
  rw [show x.toNat / 256 ^ 4 = 0 by omega, show x.toNat / 256 ^ 5 = 0 by omega,
    show x.toNat / 256 ^ 6 = 0 by omega, show x.toNat / 256 ^ 7 = 0 by omega]
  rfl

theorem wordBytes_take_append (x : UInt64) (h : x.toNat < 2 ^ 32) :
    wordBytes x = (wordBytes x).take 4 ++ List.replicate 4 0 := by
  rw [wordBytes_small x h]; simp

/-- `u64::from_be_bytes` is the specification's `toNat`. -/
theorem u64_from_be_bytes.spec (a : Array Std.U8 8#usize) :
    (core.num.U64.from_be_bytes a).val = Spec.toNat (bytes a.val) := by
  have h : (core.num.U64.from_be_bytes a).val = (BitVec.fromBEBytes (a.val.map U8.bv)).toNat := by
    unfold core.num.U64.from_be_bytes UScalar.val
    rfl
  rw [h, BitVec.fromBEBytes, BitVec.toNat_cast, SignVerify.fromLEBytes_toNat, List.foldr_reverse,
    List.foldl_map, Spec.toNat, bytes, List.foldl_map]
  congr 1
  funext n x
  rw [SignVerify.byte_toNat, Nat.add_comm]

/-- `u64::from_le_bytes` keeps the bytes. -/
theorem u64_from_le_bytes.spec (a : Array Std.U8 8#usize) :
    wordBytes (word (core.num.U64.from_le_bytes a)) = bytes a.val := by
  have h : (core.num.U64.from_le_bytes a).val = (BitVec.fromLEBytes (a.val.map U8.bv)).toNat := by
    unfold core.num.U64.from_le_bytes UScalar.val
    rfl
  have h2 : (core.num.U64.from_le_bytes a).val = Spec.toNat (bytes a.val).reverse := by
    rw [h, SignVerify.fromLEBytes_toNat, Spec.toNat, bytes, List.foldl_reverse, List.foldr_map,
      List.foldr_map]
    congr 1
    funext x n
    rw [SignVerify.byte_toNat, Nat.add_comm]
  have h3 := be_toNat (bytes a.val).reverse
  rw [List.length_reverse, bytes_length, Array.length_eq] at h3
  rw [wordBytes_eq, word_toNat, h2]
  exact (congrArg List.reverse h3).trans (List.reverse_reverse _)

/-- Little-endian bytes of a bit vector. -/
theorem toLEBytes_eq (n : ℕ) : ∀ (w : ℕ) (_ : w = 8 * n) (b : BitVec w),
    b.toLEBytes.map (fun x ↦ byte (@UScalar.mk .U8 x)) = (be n b.toNat).reverse := by
  induction n with
  | zero =>
    rintro w rfl b
    rw [BitVec.toLEBytes, ite_eq_right (by decide)]
    rfl
  | succ n ih =>
    rintro w rfl b
    have hb : b.toNat = 256 * (b.toNat / 256) + b.toNat % 256 := by omega
    have hd : (BitVec.setWidth (8 * (n + 1) - 8) (b >>> 8)).toNat = b.toNat / 256 := by
      have h1 : b.toNat < 2 ^ (8 * (n + 1)) := b.isLt
      have h2 : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
        rw [show 8 * (n + 1) = 8 * n + 8 by omega, pow_add]; norm_num
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      refine Nat.mod_eq_of_lt ?_
      rw [show 8 * (n + 1) - 8 = 8 * n by omega]
      omega
    rw [BitVec.toLEBytes, ite_eq_left (by omega), List.map_cons, ih _ (by omega), hd]
    conv_rhs => rw [hb, be_succ _ _ _ (by omega)]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    congr 1
    apply UInt8.toNat_inj.1
    rw [SignVerify.byte_toNat, BitVec.toNat_setWidth]
    simp

/-- `u64::to_le_bytes` lists the bytes. -/
theorem u64_to_le_bytes.spec (x : Std.U64) :
    bytes (core.num.U64.to_le_bytes x).val = wordBytes (word x) := by
  have h : (core.num.U64.to_le_bytes x).val = x.bv.toLEBytes.map (@UScalar.mk .U8) := by
    simp only [core.num.U64.to_le_bytes, Array.from_val, UScalarTy.U8_numBits_eq]
  rw [h, bytes, List.map_map, wordBytes_eq, word_toNat]
  exact toLEBytes_eq 8 64 rfl x.bv

/-- The bytes of a word in the opposite order. -/
theorem swap_u64.spec (x : Std.U64) :
    wordBytes (word (core.num.U64.from_be_bytes (core.num.U64.to_le_bytes x))) = be 8 x.val := by
  have h := be_toNat (be 8 x.val).reverse
  rw [List.length_reverse, be_length] at h
  rw [wordBytes_eq, word_toNat, u64_from_be_bytes.spec, u64_to_le_bytes.spec, wordBytes_eq,
    word_toNat, h, List.reverse_reverse]

/-- The bytes of a lane of a block. -/
theorem wordBytes_littleEndianLane (l : Bytes) (i : ℕ) :
    wordBytes (littleEndianLane l i) = (List.range 8).map fun k ↦ l.getD (8 * i + k) 0 := by
  refine List.ext_getElem (by simp) fun k h1 h2 ↦ byte_ext fun t ht ↦ ?_
  have hk : k < 8 := by simpa using h1
  rw [wordBytes_bit _ _ _ _ ht, littleEndianLane_bit _ _ _ (by omega), List.getElem_map,
    List.getElem_range, show (8 * k + t) / 8 = k by omega, show (8 * k + t) % 8 = t by omega]

theorem wordBytes_field (x : ℕ) : wordBytes (field x) = be 4 x ++ List.replicate 4 0 := by
  rw [field, wordBytes_littleEndianLane]
  rfl

/-- Words that spell the block `l` are its lanes. -/
theorem eq_littleEndianLane (n : ℕ) (w : ℕ → UInt64) (l : Bytes)
    (h : (List.range n).flatMap (fun i ↦ wordBytes (w i)) = l) (i : ℕ) (hi : i < n) :
    w i = littleEndianLane l i := by
  apply wordBytes_injective
  rw [wordBytes_littleEndianLane, ← h]
  refine List.ext_getElem (by simp) fun k h1 h2 ↦ ?_
  have hk : k < 8 := by simpa using h1
  rw [List.getElem_map, List.getElem_range]
  clear h h2
  induction n with
  | zero => omega
  | succ n ih =>
    have hl : ((List.range n).flatMap fun i ↦ wordBytes (w i)).length = 8 * n := by
      simp [List.length_flatMap, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hin : i < n
    · rw [List.getD_append _ _ _ _ (by omega), ih hin]
    · obtain rfl : i = n := by omega
      rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ h1]

/-- A big-endian number in two parts. -/
theorem be_add (a b x : ℕ) : be (a + b) x = be a (x / 256 ^ b) ++ be b x := by
  induction b generalizing x with
  | zero => simp [be]
  | succ b ih =>
    have h : x = 256 * (x / 256) + x % 256 := by omega
    have hb : x % 256 < 256 := Nat.mod_lt _ (by decide)
    conv_lhs => rw [h, ← Nat.add_assoc, be_succ _ _ _ hb, ih]
    conv_rhs => rw [pow_succ', ← Nat.div_div_eq_div_mul]; arg 2; rw [h, be_succ _ _ _ hb]
    rw [List.append_assoc]

/-- `word_at` reads eight bytes. -/
theorem word_at_bytes (x : Slice Std.U8) (pos : Std.Usize) (h : pos.val + 8 ≤ x.length) :
    lanes.word_at x pos ⦃ w => wordBytes (word w) = ((bytes x.val).drop pos.val).take 8 ⦄ := by
  have hm : x.val.length ≤ Usize.max := x.property
  have h : pos.val + 8 ≤ x.val.length := h
  rw [lanes.word_at]
  refine WP.spec_bind (Slice.index_usize_spec x pos (by simp; omega)) fun a0 h0 ↦ ?_
  refine WP.spec_bind (Usize.add_spec (by simp; omega)) fun j hj ↦ ?_
  refine WP.spec_bind (Slice.index_usize_spec x j (by simp at hj ⊢; omega)) fun a1 h1 ↦ ?_
  subst h1
  refine WP.spec_bind (Usize.add_spec (by simp; omega)) fun j hj2 ↦ ?_
  refine WP.spec_bind (Slice.index_usize_spec x j (by simp at hj2 ⊢; omega)) fun a1 h1 ↦ ?_
  subst h1
  refine WP.spec_bind (Usize.add_spec (by simp; omega)) fun j hj3 ↦ ?_
  refine WP.spec_bind (Slice.index_usize_spec x j (by simp at hj3 ⊢; omega)) fun a1 h1 ↦ ?_
  subst h1
  refine WP.spec_bind (Usize.add_spec (by simp; omega)) fun j hj4 ↦ ?_
  refine WP.spec_bind (Slice.index_usize_spec x j (by simp at hj4 ⊢; omega)) fun a1 h1 ↦ ?_
  subst h1
  refine WP.spec_bind (Usize.add_spec (by simp; omega)) fun j hj5 ↦ ?_
  refine WP.spec_bind (Slice.index_usize_spec x j (by simp at hj5 ⊢; omega)) fun a1 h1 ↦ ?_
  subst h1
  refine WP.spec_bind (Usize.add_spec (by simp; omega)) fun j hj6 ↦ ?_
  refine WP.spec_bind (Slice.index_usize_spec x j (by simp at hj6 ⊢; omega)) fun a1 h1 ↦ ?_
  subst h1
  refine WP.spec_bind (Usize.add_spec (by simp; omega)) fun j hj7 ↦ ?_
  refine WP.spec_bind (Slice.index_usize_spec x j (by simp at hj7 ⊢; omega)) fun a1 h1 ↦ ?_
  subst h1 h0
  rw [WP.spec_ok, u64_from_le_bytes.spec, Array.make_val]
  refine List.ext_getElem (by simp; omega) fun k h1 h2 ↦ ?_
  have hk : k < 8 := by simpa using h1
  interval_cases k <;> simp [bytes, *]

/-- `x << 32` in Rust. -/
theorem shl32.spec (x : Std.U64) : (x <<< 32#i32 : Result Std.U64) ⦃ z =>
    wordBytes (word z) = List.replicate 4 0 ++ (wordBytes (word x)).take 4 ⦄ := by
  refine WP.spec_mono (U64.ShiftLeft_IScalar_spec x 32#i32 (by simp) (by simp)) fun z hz ↦ ?_
  have h : U64.bv z = x.bv <<< 32 := hz.2
  rw [← wordBytes_shl, word, h, shiftLeft_eq _ _ (by decide)]
  rfl

/-- `x >> 32` in Rust. -/
theorem shr32.spec (x : Std.U64) : (x >>> 32#i32 : Result Std.U64) ⦃ z =>
    wordBytes (word z) = (wordBytes (word x)).drop 4 ++ List.replicate 4 0 ⦄ := by
  refine WP.spec_mono (U64.ShiftRight_IScalar_spec x 32#i32 (by simp) (by simp)) fun z hz ↦ ?_
  have h : U64.bv z = x.bv >>> 32 := hz.2
  rw [← wordBytes_shr, word, h, shiftRight_eq _ _ (by decide)]
  rfl

/-- Four zero bytes at the end bound the word. -/
theorem toNat_lt_of_wordBytes {x : UInt64} {a : Bytes} (ha : a.length = 4)
    (h : wordBytes x = a ++ List.replicate 4 0) : x.toNat < 2 ^ 32 := by
  have key : ∀ k, 4 ≤ k → k < 8 → x.toNat / 256 ^ k % 256 = 0 := fun k h1 h2 ↦ by
    have e : (wordBytes x)[k]'(by simp; omega) = 0 := by
      simp only [h]
      rw [List.getElem_append_right (by omega), List.getElem_replicate]
    have hm : 8 * k % 18446744073709551616 % 64 = 8 * k := by omega
    rw [wordBytes_getElem] at e
    have e := congrArg UInt8.toNat e
    simpa [hm, Nat.shiftRight_eq_div_pow, pow_mul] using e
  have h4 := key 4 (by decide) (by decide)
  have h5 := key 5 (by decide) (by decide)
  have h6 := key 6 (by decide) (by decide)
  have h7 := key 7 (by decide) (by decide)
  have := x.toNat_lt
  omega

theorem list4 {l : Bytes} (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- Two halves of a word, joined by `|`. -/
theorem wordBytes_or_halves {x y : UInt64} {a b : Bytes} (ha : a.length = 4) (hb : b.length = 4)
    (hx : wordBytes x = a ++ List.replicate 4 0) (hy : wordBytes y = List.replicate 4 0 ++ b) :
    wordBytes (x ||| y) = a ++ b := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4 ha
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4 hb
  rw [wordBytes_or, hx, hy]
  simp [List.replicate]

/-- Two halves of a word, joined by XOR. -/
theorem wordBytes_xor_halves {x y : UInt64} {a b : Bytes} (ha : a.length = 4) (hb : b.length = 4)
    (hx : wordBytes x = a ++ List.replicate 4 0) (hy : wordBytes y = List.replicate 4 0 ++ b) :
    wordBytes (x ^^^ y) = a ++ b := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4 ha
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4 hb
  rw [wordBytes_xor, hx, hy]
  simp [List.replicate]

end libxmss.Proofs.Search
