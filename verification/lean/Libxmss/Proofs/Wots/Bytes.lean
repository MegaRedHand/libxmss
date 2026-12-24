import Libxmss.Proofs.Run
import Libxmss.Proofs.Wots.Chunks

/-!
# Chunks and big-endian numbers

What the WOTS+C proofs need about byte strings: 1,600 bytes as 80 chunks of 20 bytes, replacing one
chunk, and adding one to a big-endian number.
-/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.Wots

/-! ### Chunks -/

/-- The 20 bytes of chunk `i`. -/
def chunk {α : Type} (l : List α) (i : ℕ) : List α := (l.drop (i * 20)).take 20

theorem bytes_chunk (l : List Std.U8) (i : ℕ) : bytes (chunk l i) = chunk (bytes l) i := by
  simp [bytes, chunk, List.map_take, List.map_drop]

/-- The specification's chunks of `c * 20` bytes are the chunks `0` to `c - 1`. -/
theorem chunks_eq (c : ℕ) (l : Bytes) (hl : l.length = c * 20) :
    Spec.chunks l Spec.N = (List.range c).map (chunk l) := by
  unfold Spec.chunks Spec.N
  induction c generalizing l with
  | zero =>
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [List.toChunks]
  | succ c ih =>
    have hne : l ≠ [] := by
      rintro rfl
      simp at hl
    rw [toChunks_eq_cons 20 (by decide) l hne, ih (l.drop 20) (by rw [List.length_drop]; omega),
      List.range_succ_eq_map]
    simp [chunk, List.drop_drop, Nat.succ_mul, Nat.add_comm]

/-- The chunks of `c * 20` elements, in order, make the list. -/
theorem flatten_chunk {α : Type} (c : ℕ) (l : List α) (hl : l.length = c * 20) :
    ((List.range c).map (chunk l)).flatten = l := by
  induction c generalizing l with
  | zero =>
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp
  | succ c ih =>
    have h := ih (l.drop 20) (by rw [List.length_drop]; omega)
    have e : (List.range c).map (chunk l ∘ Nat.succ) = (List.range c).map (chunk (l.drop 20)) := by
      refine List.map_congr_left fun i _ ↦ ?_
      simp [chunk, List.drop_drop, Nat.succ_mul, Nat.add_comm]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, e, List.flatten_cons, h]
    simp [chunk]

/-- Writing 20 elements over chunk `i` changes chunk `i` and no other. -/
theorem chunk_setSlice {α : Type} (c : ℕ) (l s : List α) (i k : ℕ) (hl : l.length = c * 20)
    (hs : s.length = 20) (hi : i < c) (hk : k < c) :
    chunk (l.setSlice! (i * 20) s) k = if k = i then s else chunk l k := by
  refine List.ext_getElem? fun j ↦ ?_
  by_cases hj : j < 20
  · simp only [chunk, List.getElem?_take, hj, ite_true, List.getElem?_drop]
    rcases Nat.lt_trichotomy k i with h | h | h
    · rw [List.setSlice!_getElem?_prefix _ _ _ _ (by omega), ite_eq_right (by omega)]
      simp only [List.getElem?_take, hj, ite_true, List.getElem?_drop]
    · subst h
      rw [List.setSlice!_getElem?_middle _ _ _ _ (by omega), ite_eq_left rfl]
      congr 1
      omega
    · rw [List.setSlice!_getElem?_suffix _ _ _ _ (by omega), ite_eq_right (by omega)]
      simp only [List.getElem?_take, hj, ite_true, List.getElem?_drop]
  · have h20 : ∀ l' : List α, (chunk l' k)[j]? = none := fun l' ↦ by
      rw [List.getElem?_eq_none]; simp [chunk]; omega
    rw [h20]
    split
    · rw [List.getElem?_eq_none]; omega
    · rw [h20]

/-- A list given by a function on `0` to `n - 1`, with its indices. -/
theorem zipIdx_map_range {α : Type} (g : ℕ → α) (n : ℕ) :
    ((List.range n).map g).zipIdx = (List.range n).map fun i ↦ (g i, i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp

/-! ### Big-endian numbers -/

theorem byte_toNat (x : Std.U8) : (byte x).toNat = x.val := rfl

theorem byte_eq (x : Std.U8) : byte x = x.val.toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [byte_toNat]
  simp

@[simp] theorem be_length (n x : ℕ) : (Spec.be n x).length = n := by simp [Spec.be]

/-- The last byte of a big-endian number is its remainder by 256. -/
theorem be_succ (n q b : ℕ) (hb : b < 256) :
    Spec.be (n + 1) (256 * q + b) = Spec.be n q ++ [b.toUInt8] := by
  simp only [Spec.be, List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_cons,
    List.map_nil, pow_zero, Nat.div_one, ← List.map_reverse, List.map_map]
  congr 1
  · refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [show (256 * q + b) / 256 = q by omega]
  · simp only [List.cons.injEq, and_true]
    apply UInt8.toNat_inj.mp
    simp

theorem toNat_append (l : Bytes) (b : UInt8) :
    Spec.toNat (l ++ [b]) = 256 * Spec.toNat l + b.toNat := by simp [Spec.toNat]

/-- A byte string is its number, written on as many bytes. -/
theorem be_toNat (l : Bytes) : Spec.be l.length (Spec.toNat l) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [toNat_append, List.length_append, List.length_singleton, be_succ _ _ _ b.toNat_lt, ih]
    simp

/-- `n` bytes hold a number modulo `256 ^ n`. -/
theorem be_mod (n x : ℕ) : Spec.be n (x % 256 ^ n) = Spec.be n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h1 : x % 256 ^ (n + 1) = 256 * (x / 256 % 256 ^ n) + x % 256 := by
      rw [pow_succ', Nat.mod_mul]; omega
    have h2 : x = 256 * (x / 256) + x % 256 := by omega
    have hb : x % 256 < 256 := Nat.mod_lt _ (by decide)
    rw [h1, be_succ _ _ _ hb, ih, ← be_succ _ _ _ hb, ← h2]

theorem toNat_be (n x : ℕ) : Spec.toNat (Spec.be n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [Spec.be, Spec.toNat, Nat.mod_one]
  | succ n ih =>
    have h2 : x = 256 * (x / 256) + x % 256 := by omega
    have hb : x % 256 < 256 := Nat.mod_lt _ (by decide)
    conv_lhs => rw [h2]
    rw [be_succ _ _ _ hb, toNat_append, ih, pow_succ', Nat.mod_mul]
    simp
    omega

end libxmss.Proofs.Wots
