import Libxmss.Code.Funs
import Mathlib.Tactic.IntervalCases
import Scheme.Keccak

/-! # Rust words and states as the specification's -/

open Aeneas Aeneas.Std Result
open leanXMSS

namespace libxmss.Proofs

/-- A Rust `u64` as Lean's. -/
def word (x : Std.U64) : UInt64 := ⟨x.bv⟩

/-- A Rust state as the specification's: the same 25 lanes, in the same order. -/
def state (a : Array Std.U64 25#usize) : Model.KeccakState :=
  ⟨(a.val.map word).toArray, by simp⟩

theorem word_xor (x y : Std.U64) : word (x ^^^ y) = word x ^^^ word y := rfl
theorem word_and (x y : Std.U64) : word (x &&& y) = word x &&& word y := rfl
theorem word_not (x : Std.U64) : word (~~~x) = ~~~word x := rfl

theorem rotateLeft_eq (b : BitVec 64) (k : ℕ) (h : k < 64) :
    (⟨b.rotateLeft k⟩ : UInt64) = Keccak.rot ⟨b⟩ k := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · apply UInt64.eq_of_toBitVec_eq
    simp [Keccak.rot, BitVec.rotateLeft_def, BitVec.ushiftRight_eq_zero]
  · interval_cases k <;>
      (apply UInt64.eq_of_toBitVec_eq; simp [Keccak.rot, BitVec.rotateLeft_def])

/-- Rust's `rotate_left` is the specification's `rot`. -/
theorem word_rotate (x : Std.U64) (n : Std.U32) (k : ℕ) (hn : n.val = k) (h : k < 64) :
    word (core.num.U64.rotate_left x n) = Keccak.rot (word x) k := by
  subst hn; exact rotateLeft_eq x.bv n.val h

section Rust

variable (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : Std.U64)

theorem index0 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 0#usize = ok a0 := by
  simp [Array.index_usize]
theorem index1 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 1#usize = ok a1 := by
  simp [Array.index_usize]
theorem index2 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 2#usize = ok a2 := by
  simp [Array.index_usize]
theorem index3 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 3#usize = ok a3 := by
  simp [Array.index_usize]
theorem index4 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 4#usize = ok a4 := by
  simp [Array.index_usize]
theorem index5 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 5#usize = ok a5 := by
  simp [Array.index_usize]
theorem index6 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 6#usize = ok a6 := by
  simp [Array.index_usize]
theorem index7 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 7#usize = ok a7 := by
  simp [Array.index_usize]
theorem index8 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 8#usize = ok a8 := by
  simp [Array.index_usize]
theorem index9 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 9#usize = ok a9 := by
  simp [Array.index_usize]
theorem index10 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 10#usize = ok a10 := by
  simp [Array.index_usize]
theorem index11 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 11#usize = ok a11 := by
  simp [Array.index_usize]
theorem index12 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 12#usize = ok a12 := by
  simp [Array.index_usize]
theorem index13 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 13#usize = ok a13 := by
  simp [Array.index_usize]
theorem index14 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 14#usize = ok a14 := by
  simp [Array.index_usize]
theorem index15 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 15#usize = ok a15 := by
  simp [Array.index_usize]
theorem index16 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 16#usize = ok a16 := by
  simp [Array.index_usize]
theorem index17 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 17#usize = ok a17 := by
  simp [Array.index_usize]
theorem index18 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 18#usize = ok a18 := by
  simp [Array.index_usize]
theorem index19 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 19#usize = ok a19 := by
  simp [Array.index_usize]
theorem index20 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 20#usize = ok a20 := by
  simp [Array.index_usize]
theorem index21 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 21#usize = ok a21 := by
  simp [Array.index_usize]
theorem index22 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 22#usize = ok a22 := by
  simp [Array.index_usize]
theorem index23 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 23#usize = ok a23 := by
  simp [Array.index_usize]
theorem index24 (h) :
    (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h).index_usize 24#usize = ok a24 := by
  simp [Array.index_usize]

theorem state_make (h) :
    state (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h) =
      #v[word a0,
        word a1,
        word a2,
        word a3,
        word a4,
        word a5,
        word a6,
        word a7,
        word a8,
        word a9,
        word a10,
        word a11,
        word a12,
        word a13,
        word a14,
        word a15,
        word a16,
        word a17,
        word a18,
        word a19,
        word a20,
        word a21,
        word a22,
        word a23,
        word a24] := by
  simp [state]

end Rust

end libxmss.Proofs
