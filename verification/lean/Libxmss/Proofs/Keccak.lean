import Libxmss.Proofs.Keccak.Lanes
import Libxmss.Proofs.Keccak.State
import Mathlib.Tactic.IntervalCases

/-!
# `keccak_f` is the specification's Keccak-f[1600]

`keccak_f.spec`: for every state, the Rust `keccak_f`, as Aeneas translates it, returns without
panicking, and what it returns is `leanXMSS.Keccak.keccakF1600` of that state.
-/

open Aeneas Aeneas.Std Result
open leanXMSS

namespace libxmss.Proofs

set_option maxRecDepth 4096 in
/-- One Rust round is the specification's round. -/
theorem round.spec (a : Array Std.U64 25#usize) (rc : Std.U64) :
    keccak.round a rc ⦃ r => state r = Keccak.round (state a) (word rc) ⦄ := by
  obtain ⟨l, hl, rfl⟩ : ∃ l : List Std.U64, ∃ hl : l.length = 25, a = Array.make 25#usize l hl :=
    ⟨a.val, by simp, by ext1; simp⟩
  match l, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24], hl =>
    simp only [keccak.round, lift, bind_ok, index0, index1, index2, index3, index4, index5, index6, index7, index8, index9, index10, index11, index12,
        index13, index14, index15, index16, index17, index18, index19, index20, index21, index22, index23, index24, WP.spec_ok]
    simp only [state_make, round_eq, linear_lanes, chi_lanes, word_xor, word_and, word_not,
      word_rotate _ 1#u32 1 rfl (by decide),
      word_rotate _ 2#u32 2 rfl (by decide),
      word_rotate _ 3#u32 3 rfl (by decide),
      word_rotate _ 6#u32 6 rfl (by decide),
      word_rotate _ 8#u32 8 rfl (by decide),
      word_rotate _ 10#u32 10 rfl (by decide),
      word_rotate _ 14#u32 14 rfl (by decide),
      word_rotate _ 15#u32 15 rfl (by decide),
      word_rotate _ 18#u32 18 rfl (by decide),
      word_rotate _ 20#u32 20 rfl (by decide),
      word_rotate _ 21#u32 21 rfl (by decide),
      word_rotate _ 25#u32 25 rfl (by decide),
      word_rotate _ 27#u32 27 rfl (by decide),
      word_rotate _ 28#u32 28 rfl (by decide),
      word_rotate _ 36#u32 36 rfl (by decide),
      word_rotate _ 39#u32 39 rfl (by decide),
      word_rotate _ 41#u32 41 rfl (by decide),
      word_rotate _ 43#u32 43 rfl (by decide),
      word_rotate _ 44#u32 44 rfl (by decide),
      word_rotate _ 45#u32 45 rfl (by decide),
      word_rotate _ 55#u32 55 rfl (by decide),
      word_rotate _ 56#u32 56 rfl (by decide),
      word_rotate _ 61#u32 61 rfl (by decide),
      word_rotate _ 62#u32 62 rfl (by decide),
      rot_zero, UInt64.xor_assoc]

/-- The round constants are the specification's. -/
theorem RC_spec (k : ℕ) (h : k < 24) :
    word (keccak.RC.val[k]'(by simp; omega)) = Keccak.keccakRC[k]'(by simp [Keccak.keccakRC]; omega) := by
  simp only [keccak.RC, Array.make_val]
  interval_cases k <;> rfl

/-- The loop from round `i` on applies the specification's rounds from `i` on. -/
theorem keccak_f_loop.spec (n : ℕ) (a : Array Std.U64 25#usize) (i : Std.Usize)
    (h : i.val + n = 24) :
    keccak.keccak_f_loop a i
      ⦃ r => state r = (Keccak.keccakRC.drop i.val).foldl Keccak.round (state a) ⦄ := by
  induction n generalizing a i with
  | zero =>
    have hi : ¬ i < 24#usize := by scalar_tac
    rw [keccak.keccak_f_loop, ite_eq_right hi, WP.spec_ok,
      List.drop_eq_nil_of_le (by simp [Keccak.keccakRC]; omega)]
    rfl
  | succ n ih =>
    have hi : i < 24#usize := by scalar_tac
    have hk : i.val < 24 := by omega
    rw [keccak.keccak_f_loop, ite_eq_left hi]
    refine WP.spec_bind (Array.index_usize_spec keccak.RC i (by simpa using hk)) fun rc hrc ↦ ?_
    refine WP.spec_bind (round.spec a rc) fun b hb ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun j hj ↦ ?_
    have hj : j.val = i.val + 1 := by simpa using hj
    refine WP.spec_mono (ih b j (by omega)) fun r hr ↦ ?_
    rw [hr, hb, hrc, RC_spec i.val hk, hj,
      List.drop_eq_getElem_cons (i := i.val) (by simp [Keccak.keccakRC]; omega), List.foldl_cons]

/-- The Rust `keccak_f` returns on every state, and returns the specification's Keccak-f[1600]. -/
theorem keccak_f.spec (a : Array Std.U64 25#usize) :
    keccak.keccak_f a ⦃ r => state r = Keccak.keccakF1600 (state a) ⦄ := by
  simpa [keccak.keccak_f, Keccak.keccakF1600] using keccak_f_loop.spec 24 a 0#usize (by simp)

end libxmss.Proofs
