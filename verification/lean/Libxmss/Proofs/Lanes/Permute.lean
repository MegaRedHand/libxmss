import Libxmss.Proofs.Keccak
import Libxmss.Proofs.Lanes.Lawful

/-! # The permutation of the engine is the specification's, in every lane

The operations of a lawful kernel never fail, so a round is a pure function of its registers
(`Lawful.xor` … name the results). Lane `k` of that function is the specification's round. -/

open Aeneas Aeneas.Std Result
open leanXMSS

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- Lane `k` of a state. -/
def Lawful.state (a : Array S 25#usize) (k : ℕ) : Model.KeccakState :=
  Vector.ofFn fun i : Fin 25 ↦ K.lane a.val[i.val]! k

/-- What a computation returns. -/
noncomputable def returned (x : Result S) : S := Classical.epsilon fun a ↦ x = ok a

theorem ok_returned {x : Result S} {p : S → Prop} (h : x ⦃ r => p r ⦄) :
    x = ok (returned x) ∧ p (returned x) := by
  have hx : x = ok (returned x) := by
    refine Classical.epsilon_spec (p := fun a ↦ x = ok a) ?_
    cases x with
    | ret a => exact ⟨a, rfl⟩
    | vis e k => simp at h
    | div => simp at h
  exact ⟨hx, by rwa [hx, WP.spec_ok] at h⟩

namespace Lawful

/-! The results of the operations, under names of their own: `simp` would rewrite the operation
inside `returned` again. -/

noncomputable def splatOf (_K : Lawful L) (x : Std.U64) : S := returned (L.splat x)
noncomputable def xorOf (_K : Lawful L) (a b : S) : S := returned (L.xor a b)
noncomputable def xor3Of (_K : Lawful L) (a b c : S) : S := returned (L.xor3 a b c)
noncomputable def xorRotatedOf (_K : Lawful L) (a b : S) : S := returned (L.xor_rotated a b)
noncomputable def xorRotateOf (_K : Lawful L) (l r : Std.I32) (a b : S) : S :=
  returned (L.xor_rotate l r a b)
noncomputable def chiOf (_K : Lawful L) (a b c : S) : S := returned (L.chi a b c)

theorem splat_ok (x : Std.U64) : L.splat x = ok (K.splatOf x) := (ok_returned (K.splat x)).1
theorem xor_ok (a b : S) : L.xor a b = ok (K.xorOf a b) := (ok_returned (K.xor a b)).1
theorem xor3_ok (a b c : S) : L.xor3 a b c = ok (K.xor3Of a b c) :=
  (ok_returned (K.xor3 a b c)).1
theorem xor_rotated_ok (a b : S) : L.xor_rotated a b = ok (K.xorRotatedOf a b) :=
  (ok_returned (K.xor_rotated a b)).1
theorem chi_ok (a b c : S) : L.chi a b c = ok (K.chiOf a b c) := (ok_returned (K.chi a b c)).1

section Lane

variable {k : ℕ} (hk : k < K.width)
include hk

theorem lane_splat (x : Std.U64) : K.lane (K.splatOf x) k = word x :=
  (ok_returned (K.splat x)).2 k hk
theorem lane_xor (a b : S) : K.lane (K.xorOf a b) k = K.lane a k ^^^ K.lane b k :=
  (ok_returned (K.xor a b)).2 k hk
theorem lane_xor3 (a b c : S) :
    K.lane (K.xor3Of a b c) k = K.lane a k ^^^ K.lane b k ^^^ K.lane c k :=
  (ok_returned (K.xor3 a b c)).2 k hk
theorem lane_xor_rotated (a b : S) :
    K.lane (K.xorRotatedOf a b) k = K.lane a k ^^^ Keccak.rot (K.lane b k) 1 :=
  (ok_returned (K.xor_rotated a b)).2 k hk
theorem lane_chi (a b c : S) :
    K.lane (K.chiOf a b c) k = K.lane a k ^^^ (~~~K.lane b k &&& K.lane c k) :=
  (ok_returned (K.chi a b c)).2 k hk

end Lane

/-- The rotations of Keccak: `n` to the left, `r` to the right. -/
def Rotation (l r : Std.I32) (n : ℕ) : Prop := l.val = n ∧ r.val = 64 - n ∧ 0 < n ∧ n < 64

theorem xor_rotate_ok {l r : Std.I32} {n : ℕ} (h : Rotation l r n) (a b : S) :
    L.xor_rotate l r a b = ok (K.xorRotateOf l r a b) :=
  (ok_returned (K.xor_rotate l r n h.1 h.2.1 h.2.2.1 h.2.2.2 a b)).1

theorem lane_xor_rotate {l r : Std.I32} {n : ℕ} (h : Rotation l r n) {k : ℕ} (hk : k < K.width)
    (a b : S) : K.lane (K.xorRotateOf l r a b) k = Keccak.rot (K.lane a k ^^^ K.lane b k) n :=
  (ok_returned (K.xor_rotate l r n h.1 h.2.1 h.2.2.1 h.2.2.2 a b)).2 k hk

theorem rotation1 : Rotation 1#i32 63#i32 1 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation2 : Rotation 2#i32 62#i32 2 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation3 : Rotation 3#i32 61#i32 3 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation6 : Rotation 6#i32 58#i32 6 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation8 : Rotation 8#i32 56#i32 8 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation10 : Rotation 10#i32 54#i32 10 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation14 : Rotation 14#i32 50#i32 14 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation15 : Rotation 15#i32 49#i32 15 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation18 : Rotation 18#i32 46#i32 18 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation20 : Rotation 20#i32 44#i32 20 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation21 : Rotation 21#i32 43#i32 21 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation25 : Rotation 25#i32 39#i32 25 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation27 : Rotation 27#i32 37#i32 27 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation28 : Rotation 28#i32 36#i32 28 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation36 : Rotation 36#i32 28#i32 36 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation39 : Rotation 39#i32 25#i32 39 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation41 : Rotation 41#i32 23#i32 41 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation43 : Rotation 43#i32 21#i32 43 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation44 : Rotation 44#i32 20#i32 44 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation45 : Rotation 45#i32 19#i32 45 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation55 : Rotation 55#i32 9#i32 55 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation56 : Rotation 56#i32 8#i32 56 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation61 : Rotation 61#i32 3#i32 61 := ⟨rfl, rfl, by decide, by decide⟩
theorem rotation62 : Rotation 62#i32 2#i32 62 := ⟨rfl, rfl, by decide, by decide⟩

theorem state_make (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
    a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : S) (h) (k : ℕ) :
    K.state (Array.make 25#usize [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
      a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] h) k =
      #v[K.lane a0 k, K.lane a1 k, K.lane a2 k, K.lane a3 k, K.lane a4 k, K.lane a5 k, K.lane a6 k,
        K.lane a7 k, K.lane a8 k, K.lane a9 k, K.lane a10 k, K.lane a11 k, K.lane a12 k,
        K.lane a13 k, K.lane a14 k, K.lane a15 k, K.lane a16 k, K.lane a17 k, K.lane a18 k,
        K.lane a19 k, K.lane a20 k, K.lane a21 k, K.lane a22 k, K.lane a23 k, K.lane a24 k] := by
  ext i hi
  simp only [state, Vector.getElem_ofFn, Array.make_val]
  interval_cases i <;> rfl

end Lawful

/-- An element of an array written out, for a literal index. -/
theorem index_make {m : Std.Usize} (l : List S) (h : l.length = m.val) (i : Std.Usize) (n : ℕ)
    (hn : i.val = n) (hm : n < m.val) :
    (Array.make m l h).index_usize i = ok (l.getD n default) := by
  have : n < l.length := by rw [h]; exact hm
  simp [Array.index_usize, hn, this]

omit [Inhabited S] in
/-- The same for a write. -/
theorem update_make {m : Std.Usize} (l : List S) (h : l.length = m.val) (i : Std.Usize) (n : ℕ)
    (hn : i.val = n) (hm : n < m.val) (x : S) :
    (Array.make m l h).update i x = ok (Array.make m (l.set n x) (by simpa using h)) := by
  have : n < l.length := by rw [h]; exact hm
  simp only [Array.update, Array.getElem?_Usize_eq, Array.make_val, hn, List.getElem?_eq_getElem this]
  congr 1

omit [Inhabited S] in
theorem exists_make {m : Std.Usize} (a : Array S m) :
    ∃ l : List S, ∃ hl : l.length = m.val, a = Array.make m l hl :=
  ⟨a.val, by simp, by ext1; simp⟩

open Lawful

/-- Lane `k` of `c` holds the parities of the columns of lane `k` of `a`. -/
def Lawful.Parities (a : Array S 25#usize) (c : Array S 5#usize) (k : ℕ) : Prop :=
  ∀ x < 5, K.lane c.val[x]! k = K.lane a.val[x]! k ^^^ (K.lane a.val[x + 5]! k ^^^
    (K.lane a.val[x + 10]! k ^^^ (K.lane a.val[x + 15]! k ^^^ K.lane a.val[x + 20]! k)))

set_option maxRecDepth 4096 in
theorem parities.spec (a : Array S 25#usize) :
    kernels.parities L a ⦃ c => ∀ k < K.width, K.Parities a c k ⦄ := by
  obtain ⟨l, hl, rfl⟩ := exists_make a
  match l, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24], hl =>
    simp only [kernels.parities, bind_ok, WP.spec_ok, K.xor3_ok, List.getD_cons_zero,
      List.getD_cons_succ,
      index_make (m := 25#usize) _ _ 0#usize 0 rfl (by decide),
      index_make (m := 25#usize) _ _ 1#usize 1 rfl (by decide),
      index_make (m := 25#usize) _ _ 2#usize 2 rfl (by decide),
      index_make (m := 25#usize) _ _ 3#usize 3 rfl (by decide),
      index_make (m := 25#usize) _ _ 4#usize 4 rfl (by decide),
      index_make (m := 25#usize) _ _ 5#usize 5 rfl (by decide),
      index_make (m := 25#usize) _ _ 6#usize 6 rfl (by decide),
      index_make (m := 25#usize) _ _ 7#usize 7 rfl (by decide),
      index_make (m := 25#usize) _ _ 8#usize 8 rfl (by decide),
      index_make (m := 25#usize) _ _ 9#usize 9 rfl (by decide),
      index_make (m := 25#usize) _ _ 10#usize 10 rfl (by decide),
      index_make (m := 25#usize) _ _ 11#usize 11 rfl (by decide),
      index_make (m := 25#usize) _ _ 12#usize 12 rfl (by decide),
      index_make (m := 25#usize) _ _ 13#usize 13 rfl (by decide),
      index_make (m := 25#usize) _ _ 14#usize 14 rfl (by decide),
      index_make (m := 25#usize) _ _ 15#usize 15 rfl (by decide),
      index_make (m := 25#usize) _ _ 16#usize 16 rfl (by decide),
      index_make (m := 25#usize) _ _ 17#usize 17 rfl (by decide),
      index_make (m := 25#usize) _ _ 18#usize 18 rfl (by decide),
      index_make (m := 25#usize) _ _ 19#usize 19 rfl (by decide),
      index_make (m := 25#usize) _ _ 20#usize 20 rfl (by decide),
      index_make (m := 25#usize) _ _ 21#usize 21 rfl (by decide),
      index_make (m := 25#usize) _ _ 22#usize 22 rfl (by decide),
      index_make (m := 25#usize) _ _ 23#usize 23 rfl (by decide),
      index_make (m := 25#usize) _ _ 24#usize 24 rfl (by decide)]
    intro k hk x hx
    simp only [Array.make_val]
    interval_cases x <;> simp [K.lane_xor3 hk, UInt64.xor_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- One round is the specification's round, in every lane. The parities stay right, and what `out` held
before does not matter. -/
theorem kernels_round.spec (a out : Array S 25#usize) (c : Array S 5#usize) (rc : Std.U64)
    (hc : ∀ k < K.width, K.Parities a c k) :
    kernels.round L a c rc out ⦃ r => ∀ k < K.width,
      K.state r.2 k = Keccak.round (K.state a k) (word rc) ∧ K.Parities r.2 r.1 k ⦄ := by
  obtain ⟨l, hl, rfl⟩ := exists_make a
  obtain ⟨m, hm, rfl⟩ := exists_make out
  obtain ⟨n, hn, rfl⟩ := exists_make c
  match l, hl, m, hm, n, hn with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24], hl,
    [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19,
      o20, o21, o22, o23, o24], hm,
    [c0, c1, c2, c3, c4], hn =>
    simp only [kernels.round, bind_ok, WP.spec_ok, K.splat_ok, K.xor_ok,
      K.xor_rotated_ok, K.chi_ok, List.getD_cons_zero, List.getD_cons_succ,
      List.set_cons_zero, List.set_cons_succ,
      index_make (m := 25#usize) _ _ 0#usize 0 rfl (by decide),
      index_make (m := 25#usize) _ _ 1#usize 1 rfl (by decide),
      index_make (m := 25#usize) _ _ 2#usize 2 rfl (by decide),
      index_make (m := 25#usize) _ _ 3#usize 3 rfl (by decide),
      index_make (m := 25#usize) _ _ 4#usize 4 rfl (by decide),
      index_make (m := 25#usize) _ _ 5#usize 5 rfl (by decide),
      index_make (m := 25#usize) _ _ 6#usize 6 rfl (by decide),
      index_make (m := 25#usize) _ _ 7#usize 7 rfl (by decide),
      index_make (m := 25#usize) _ _ 8#usize 8 rfl (by decide),
      index_make (m := 25#usize) _ _ 9#usize 9 rfl (by decide),
      index_make (m := 25#usize) _ _ 10#usize 10 rfl (by decide),
      index_make (m := 25#usize) _ _ 11#usize 11 rfl (by decide),
      index_make (m := 25#usize) _ _ 12#usize 12 rfl (by decide),
      index_make (m := 25#usize) _ _ 13#usize 13 rfl (by decide),
      index_make (m := 25#usize) _ _ 14#usize 14 rfl (by decide),
      index_make (m := 25#usize) _ _ 15#usize 15 rfl (by decide),
      index_make (m := 25#usize) _ _ 16#usize 16 rfl (by decide),
      index_make (m := 25#usize) _ _ 17#usize 17 rfl (by decide),
      index_make (m := 25#usize) _ _ 18#usize 18 rfl (by decide),
      index_make (m := 25#usize) _ _ 19#usize 19 rfl (by decide),
      index_make (m := 25#usize) _ _ 20#usize 20 rfl (by decide),
      index_make (m := 25#usize) _ _ 21#usize 21 rfl (by decide),
      index_make (m := 25#usize) _ _ 22#usize 22 rfl (by decide),
      index_make (m := 25#usize) _ _ 23#usize 23 rfl (by decide),
      index_make (m := 25#usize) _ _ 24#usize 24 rfl (by decide),
      index_make (m := 5#usize) _ _ 0#usize 0 rfl (by decide),
      index_make (m := 5#usize) _ _ 1#usize 1 rfl (by decide),
      index_make (m := 5#usize) _ _ 2#usize 2 rfl (by decide),
      index_make (m := 5#usize) _ _ 3#usize 3 rfl (by decide),
      index_make (m := 5#usize) _ _ 4#usize 4 rfl (by decide),
      update_make (m := 25#usize) _ _ 0#usize 0 rfl (by decide),
      update_make (m := 25#usize) _ _ 1#usize 1 rfl (by decide),
      update_make (m := 25#usize) _ _ 2#usize 2 rfl (by decide),
      update_make (m := 25#usize) _ _ 3#usize 3 rfl (by decide),
      update_make (m := 25#usize) _ _ 4#usize 4 rfl (by decide),
      update_make (m := 25#usize) _ _ 5#usize 5 rfl (by decide),
      update_make (m := 25#usize) _ _ 6#usize 6 rfl (by decide),
      update_make (m := 25#usize) _ _ 7#usize 7 rfl (by decide),
      update_make (m := 25#usize) _ _ 8#usize 8 rfl (by decide),
      update_make (m := 25#usize) _ _ 9#usize 9 rfl (by decide),
      update_make (m := 25#usize) _ _ 10#usize 10 rfl (by decide),
      update_make (m := 25#usize) _ _ 11#usize 11 rfl (by decide),
      update_make (m := 25#usize) _ _ 12#usize 12 rfl (by decide),
      update_make (m := 25#usize) _ _ 13#usize 13 rfl (by decide),
      update_make (m := 25#usize) _ _ 14#usize 14 rfl (by decide),
      update_make (m := 25#usize) _ _ 15#usize 15 rfl (by decide),
      update_make (m := 25#usize) _ _ 16#usize 16 rfl (by decide),
      update_make (m := 25#usize) _ _ 17#usize 17 rfl (by decide),
      update_make (m := 25#usize) _ _ 18#usize 18 rfl (by decide),
      update_make (m := 25#usize) _ _ 19#usize 19 rfl (by decide),
      update_make (m := 25#usize) _ _ 20#usize 20 rfl (by decide),
      update_make (m := 25#usize) _ _ 21#usize 21 rfl (by decide),
      update_make (m := 25#usize) _ _ 22#usize 22 rfl (by decide),
      update_make (m := 25#usize) _ _ 23#usize 23 rfl (by decide),
      update_make (m := 25#usize) _ _ 24#usize 24 rfl (by decide),
      K.xor_rotate_ok rotation1,
      K.xor_rotate_ok rotation2,
      K.xor_rotate_ok rotation3,
      K.xor_rotate_ok rotation6,
      K.xor_rotate_ok rotation8,
      K.xor_rotate_ok rotation10,
      K.xor_rotate_ok rotation14,
      K.xor_rotate_ok rotation15,
      K.xor_rotate_ok rotation18,
      K.xor_rotate_ok rotation20,
      K.xor_rotate_ok rotation21,
      K.xor_rotate_ok rotation25,
      K.xor_rotate_ok rotation27,
      K.xor_rotate_ok rotation28,
      K.xor_rotate_ok rotation36,
      K.xor_rotate_ok rotation39,
      K.xor_rotate_ok rotation41,
      K.xor_rotate_ok rotation43,
      K.xor_rotate_ok rotation44,
      K.xor_rotate_ok rotation45,
      K.xor_rotate_ok rotation55,
      K.xor_rotate_ok rotation56,
      K.xor_rotate_ok rotation61,
      K.xor_rotate_ok rotation62]
    intro k hk
    have h0 := hc k hk 0 (by decide)
    have h1 := hc k hk 1 (by decide)
    have h2 := hc k hk 2 (by decide)
    have h3 := hc k hk 3 (by decide)
    have h4 := hc k hk 4 (by decide)
    simp at h0 h1 h2 h3 h4
    constructor
    · simp only [K.state_make, round_eq, linear_lanes, chi_lanes, K.lane_splat hk, K.lane_xor hk,
        K.lane_xor_rotated hk, K.lane_chi hk, rot_zero, UInt64.xor_assoc, h0, h1, h2, h3, h4,
      K.lane_xor_rotate rotation1 hk,
      K.lane_xor_rotate rotation2 hk,
      K.lane_xor_rotate rotation3 hk,
      K.lane_xor_rotate rotation6 hk,
      K.lane_xor_rotate rotation8 hk,
      K.lane_xor_rotate rotation10 hk,
      K.lane_xor_rotate rotation14 hk,
      K.lane_xor_rotate rotation15 hk,
      K.lane_xor_rotate rotation18 hk,
      K.lane_xor_rotate rotation20 hk,
      K.lane_xor_rotate rotation21 hk,
      K.lane_xor_rotate rotation25 hk,
      K.lane_xor_rotate rotation27 hk,
      K.lane_xor_rotate rotation28 hk,
      K.lane_xor_rotate rotation36 hk,
      K.lane_xor_rotate rotation39 hk,
      K.lane_xor_rotate rotation41 hk,
      K.lane_xor_rotate rotation43 hk,
      K.lane_xor_rotate rotation44 hk,
      K.lane_xor_rotate rotation45 hk,
      K.lane_xor_rotate rotation55 hk,
      K.lane_xor_rotate rotation56 hk,
      K.lane_xor_rotate rotation61 hk,
      K.lane_xor_rotate rotation62 hk]
    · intro x hx
      simp only [Array.make_val]
      interval_cases x <;> simp [K.lane_xor hk, UInt64.xor_assoc]

/-- The rounds from `i` on, an even number `2 n` of them. -/
theorem rounds_loop.spec (n : ℕ) (count : Std.Usize) (hcount : count.val ≤ 24)
    (a b : Array S 25#usize) (c : Array S 5#usize) (i : Std.Usize) (h : i.val + 2 * n = count.val)
    (hc : ∀ k < K.width, K.Parities a c k) :
    kernels.rounds_loop L count a b c i ⦃ r => ∀ k < K.width,
      K.state r.1 k = ((Keccak.keccakRC.take count.val).drop i.val).foldl Keccak.round (K.state a k) ∧
        K.Parities r.1 r.2 k ⦄ := by
  induction n generalizing a b c i with
  | zero =>
    have hi : ¬ i < count := by scalar_tac
    rw [kernels.rounds_loop, ite_eq_right hi, WP.spec_ok,
      List.drop_eq_nil_of_le (by simp; omega)]
    exact fun k hk ↦ ⟨rfl, hc k hk⟩
  | succ n ih =>
    have hi : i < count := by scalar_tac
    have h1 : i.val + 1 < 24 := by omega
    have hlen : (Keccak.keccakRC.take count.val).length = count.val := by
      simp [Keccak.keccakRC]; omega
    rw [kernels.rounds_loop, ite_eq_left hi]
    refine WP.spec_bind (Array.index_usize_spec keccak.RC i (by simp; omega)) fun rc hrc ↦ ?_
    refine WP.spec_bind (kernels_round.spec K a b c rc hc) fun ⟨c1, b1⟩ hb ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun j hj ↦ ?_
    have hj : j.val = i.val + 1 := by simpa using hj
    refine WP.spec_bind (Array.index_usize_spec keccak.RC j (by simp; omega)) fun rd hrd ↦ ?_
    refine WP.spec_bind (kernels_round.spec K b1 a c1 rd fun k hk ↦ (hb k hk).2)
      fun ⟨c2, a1⟩ ha ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun j' hj' ↦ ?_
    have hj' : j'.val = i.val + 2 := by simpa using hj'
    refine WP.spec_mono (ih a1 b1 c2 j' (by omega) fun k hk ↦ (ha k hk).2) fun r hr k hkw ↦ ?_
    refine ⟨?_, (hr k hkw).2⟩
    have ea := (ha k hkw).1
    have eb := (hb k hkw).1
    simp only at ea eb
    have hrd' : word rd = word (keccak.RC.val[i.val + 1]'(by simp; omega)) := by
      rw [hrd]; simp only [hj]
    rw [(hr k hkw).1, ea, eb, hrc, hrd', RC_spec i.val (by omega), RC_spec (i.val + 1) h1, hj',
      List.drop_eq_getElem_cons (i := i.val) (by omega),
      List.drop_eq_getElem_cons (i := i.val + 1) (by omega), List.foldl_cons, List.foldl_cons,
      List.getElem_take, List.getElem_take]

theorem rounds.spec (a : Array S 25#usize) (count : Std.Usize) (n : ℕ) (h : 2 * n = count.val)
    (hcount : count.val ≤ 24) :
    kernels.rounds L a count ⦃ r => ∀ k < K.width,
      K.state r.1 k = (Keccak.keccakRC.take count.val).foldl Keccak.round (K.state a k) ∧
        K.Parities r.1 r.2 k ⦄ := by
  refine WP.spec_bind (parities.spec K a) fun c hc ↦ ?_
  simpa using rounds_loop.spec K n count hcount a a c 0#usize (by simpa using h) hc

set_option maxRecDepth 4096 in
/-- So is the round for a CPU whose registers hold a state. -/
theorem round_in_registers.spec (a : Array S 25#usize) (rc : Std.U64) :
    kernels.round_in_registers L a rc
      ⦃ r => ∀ k < K.width, K.state r k = Keccak.round (K.state a k) (word rc) ⦄ := by
  obtain ⟨l, hl, rfl⟩ := exists_make a
  match l, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24], hl =>
    simp only [kernels.round_in_registers, bind_ok, WP.spec_ok, K.splat_ok, K.xor_ok, K.xor3_ok,
      K.xor_rotated_ok, K.chi_ok, List.getD_cons_zero, List.getD_cons_succ,
      index_make (m := 25#usize) _ _ 0#usize 0 rfl (by decide),
      index_make (m := 25#usize) _ _ 1#usize 1 rfl (by decide),
      index_make (m := 25#usize) _ _ 2#usize 2 rfl (by decide),
      index_make (m := 25#usize) _ _ 3#usize 3 rfl (by decide),
      index_make (m := 25#usize) _ _ 4#usize 4 rfl (by decide),
      index_make (m := 25#usize) _ _ 5#usize 5 rfl (by decide),
      index_make (m := 25#usize) _ _ 6#usize 6 rfl (by decide),
      index_make (m := 25#usize) _ _ 7#usize 7 rfl (by decide),
      index_make (m := 25#usize) _ _ 8#usize 8 rfl (by decide),
      index_make (m := 25#usize) _ _ 9#usize 9 rfl (by decide),
      index_make (m := 25#usize) _ _ 10#usize 10 rfl (by decide),
      index_make (m := 25#usize) _ _ 11#usize 11 rfl (by decide),
      index_make (m := 25#usize) _ _ 12#usize 12 rfl (by decide),
      index_make (m := 25#usize) _ _ 13#usize 13 rfl (by decide),
      index_make (m := 25#usize) _ _ 14#usize 14 rfl (by decide),
      index_make (m := 25#usize) _ _ 15#usize 15 rfl (by decide),
      index_make (m := 25#usize) _ _ 16#usize 16 rfl (by decide),
      index_make (m := 25#usize) _ _ 17#usize 17 rfl (by decide),
      index_make (m := 25#usize) _ _ 18#usize 18 rfl (by decide),
      index_make (m := 25#usize) _ _ 19#usize 19 rfl (by decide),
      index_make (m := 25#usize) _ _ 20#usize 20 rfl (by decide),
      index_make (m := 25#usize) _ _ 21#usize 21 rfl (by decide),
      index_make (m := 25#usize) _ _ 22#usize 22 rfl (by decide),
      index_make (m := 25#usize) _ _ 23#usize 23 rfl (by decide),
      index_make (m := 25#usize) _ _ 24#usize 24 rfl (by decide),
      K.xor_rotate_ok rotation1, K.xor_rotate_ok rotation2, K.xor_rotate_ok rotation3,
      K.xor_rotate_ok rotation6, K.xor_rotate_ok rotation8, K.xor_rotate_ok rotation10,
      K.xor_rotate_ok rotation14, K.xor_rotate_ok rotation15, K.xor_rotate_ok rotation18,
      K.xor_rotate_ok rotation20, K.xor_rotate_ok rotation21, K.xor_rotate_ok rotation25,
      K.xor_rotate_ok rotation27, K.xor_rotate_ok rotation28, K.xor_rotate_ok rotation36,
      K.xor_rotate_ok rotation39, K.xor_rotate_ok rotation41, K.xor_rotate_ok rotation43,
      K.xor_rotate_ok rotation44, K.xor_rotate_ok rotation45, K.xor_rotate_ok rotation55,
      K.xor_rotate_ok rotation56, K.xor_rotate_ok rotation61, K.xor_rotate_ok rotation62]
    intro k hk
    simp only [K.state_make, round_eq, linear_lanes, chi_lanes, K.lane_splat hk, K.lane_xor hk,
      K.lane_xor3 hk, K.lane_xor_rotated hk, K.lane_chi hk, rot_zero, UInt64.xor_assoc,
      K.lane_xor_rotate rotation1 hk, K.lane_xor_rotate rotation2 hk,
      K.lane_xor_rotate rotation3 hk, K.lane_xor_rotate rotation6 hk,
      K.lane_xor_rotate rotation8 hk, K.lane_xor_rotate rotation10 hk,
      K.lane_xor_rotate rotation14 hk, K.lane_xor_rotate rotation15 hk,
      K.lane_xor_rotate rotation18 hk, K.lane_xor_rotate rotation20 hk,
      K.lane_xor_rotate rotation21 hk, K.lane_xor_rotate rotation25 hk,
      K.lane_xor_rotate rotation27 hk, K.lane_xor_rotate rotation28 hk,
      K.lane_xor_rotate rotation36 hk, K.lane_xor_rotate rotation39 hk,
      K.lane_xor_rotate rotation41 hk, K.lane_xor_rotate rotation43 hk,
      K.lane_xor_rotate rotation44 hk, K.lane_xor_rotate rotation45 hk,
      K.lane_xor_rotate rotation55 hk, K.lane_xor_rotate rotation56 hk,
      K.lane_xor_rotate rotation61 hk, K.lane_xor_rotate rotation62 hk]

/-- The rounds from `i` on, `n` of them. -/
theorem rounds_in_registers_loop.spec (n : ℕ) (count : Std.Usize) (hcount : count.val ≤ 24)
    (a : Array S 25#usize) (i : Std.Usize) (h : i.val + n = count.val) :
    kernels.rounds_in_registers_loop L count a i ⦃ r => ∀ k < K.width,
      K.state r k =
        ((Keccak.keccakRC.take count.val).drop i.val).foldl Keccak.round (K.state a k) ⦄ := by
  have hlen : (Keccak.keccakRC.take count.val).length = count.val := by
    simp [Keccak.keccakRC]; omega
  induction n generalizing a i with
  | zero =>
    have hi : ¬ i < count := by scalar_tac
    rw [kernels.rounds_in_registers_loop, ite_eq_right hi, WP.spec_ok,
      List.drop_eq_nil_of_le (by omega)]
    exact fun _ _ ↦ rfl
  | succ n ih =>
    have hi : i < count := by scalar_tac
    have hk : i.val < 24 := by omega
    rw [kernels.rounds_in_registers_loop, ite_eq_left hi]
    refine WP.spec_bind (Array.index_usize_spec keccak.RC i (by simpa using hk)) fun rc hrc ↦ ?_
    refine WP.spec_bind (round_in_registers.spec K a rc) fun b hb ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun j hj ↦ ?_
    have hj : j.val = i.val + 1 := by simpa using hj
    refine WP.spec_mono (ih b j (by omega)) fun r hr k hkw ↦ ?_
    rw [hr k hkw, hb k hkw, hrc, RC_spec i.val hk, hj,
      List.drop_eq_getElem_cons (i := i.val) (by omega), List.foldl_cons, List.getElem_take]

/-- The permutation is the specification's Keccak-f[1600], in every lane. -/
theorem permute.spec (a : Array S 25#usize) :
    kernels.permute L a ⦃ r => ∀ k < K.width, K.state r k = Keccak.keccakF1600 (K.state a k) ⦄ := by
  refine WP.spec_bind (rounds.spec K a 24#usize 12 rfl (by decide)) fun ⟨b, c⟩ hb ↦ ?_
  change ok b ⦃ _ ⦄
  rw [WP.spec_ok]
  exact fun k hk ↦ (hb k hk).1

theorem index_RC22 :
    Array.index_usize keccak.RC 22#usize = ok (keccak.RC.val[22]'(by simp)) := by
  simp [Array.index_usize]

theorem index_RC23 :
    Array.index_usize keccak.RC 23#usize = ok (keccak.RC.val[23]'(by simp)) := by
  simp [Array.index_usize]

set_option maxRecDepth 4096 in
/-- The first row of the last round of `d`, whose columns have the parities `c`. -/
theorem last_round.spec (d : Array S 25#usize) (c : Array S 5#usize)
    (hc : ∀ k < K.width, K.Parities d c k) :
    kernels.last_round L d c ⦃ r => ∀ k < K.width, ∀ i < 5, K.lane r.val[i]! k =
      Keccak.lane (Keccak.round (K.state d k) (word (keccak.RC.val[23]'(by simp)))) i ⦄ := by
  unfold kernels.last_round
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = keccak.RC.val[23]'(by simp) := ⟨_, rfl⟩
  have index_rc := index_RC23
  rw [← hrc] at index_rc ⊢
  obtain ⟨l, hl, rfl⟩ := exists_make d
  obtain ⟨n, hn, rfl⟩ := exists_make c
  match l, hl, n, hn with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24], hl,
    [c0, c1, c2, c3, c4], hn =>
    simp only [bind_ok, WP.spec_ok, K.splat_ok, K.xor_ok, index_rc,
      K.xor_rotated_ok, K.chi_ok, List.getD_cons_zero, List.getD_cons_succ,
      index_make (m := 25#usize) _ _ 0#usize 0 rfl (by decide),
      index_make (m := 25#usize) _ _ 6#usize 6 rfl (by decide),
      index_make (m := 25#usize) _ _ 12#usize 12 rfl (by decide),
      index_make (m := 25#usize) _ _ 18#usize 18 rfl (by decide),
      index_make (m := 25#usize) _ _ 24#usize 24 rfl (by decide),
      index_make (m := 5#usize) _ _ 0#usize 0 rfl (by decide),
      index_make (m := 5#usize) _ _ 1#usize 1 rfl (by decide),
      index_make (m := 5#usize) _ _ 2#usize 2 rfl (by decide),
      index_make (m := 5#usize) _ _ 3#usize 3 rfl (by decide),
      index_make (m := 5#usize) _ _ 4#usize 4 rfl (by decide),
      K.xor_rotate_ok rotation14,
      K.xor_rotate_ok rotation21,
      K.xor_rotate_ok rotation43,
      K.xor_rotate_ok rotation44]
    intro k hk i hi
    have h0 := hc k hk 0 (by decide)
    have h1 := hc k hk 1 (by decide)
    have h2 := hc k hk 2 (by decide)
    have h3 := hc k hk 3 (by decide)
    have h4 := hc k hk 4 (by decide)
    simp at h0 h1 h2 h3 h4
    simp only [K.state_make, round_eq, linear_lanes, chi_lanes, rot_zero, Array.make_val]
    interval_cases i <;>
      simp [Keccak.lane, K.lane_splat hk, K.lane_xor hk, K.lane_xor_rotated hk,
        K.lane_chi hk, UInt64.xor_assoc, h0, h1, h2, h3, h4,
        K.lane_xor_rotate rotation14 hk,
      K.lane_xor_rotate rotation21 hk,
      K.lane_xor_rotate rotation43 hk,
      K.lane_xor_rotate rotation44 hk]

/-- The first row of the permutation. -/
theorem permute_first.spec (a : Array S 25#usize) :
    kernels.permute_first L a ⦃ r => ∀ k < K.width, ∀ i < 5,
      K.lane r.val[i]! k = Keccak.lane (Keccak.keccakF1600 (K.state a k)) i ⦄ := by
  refine WP.spec_bind (rounds.spec K a 22#usize 11 rfl (by decide)) fun ⟨b, c⟩ hb ↦ ?_
  simp only [index_RC22, bind_ok]
  refine WP.spec_bind (kernels_round.spec K b b c _ fun k hk ↦ (hb k hk).2) fun ⟨c, d⟩ hd ↦ ?_
  refine WP.spec_mono (last_round.spec K d c fun k hk ↦ (hd k hk).2) fun r hr k hk i hi ↦ ?_
  have e := (hd k hk).1
  simp only at e
  rw [hr k hk i hi, e, (hb k hk).1, RC_spec 22 (by decide), RC_spec 23 (by decide)]
  rfl

/-- The same, however a round is done. -/
theorem permute_first_of_many.spec (a : Array S 25#usize) :
    kernels.permute_first_of_many L a ⦃ r => ∀ k < K.width, ∀ i < 5,
      K.lane r.val[i]! k = Keccak.lane (Keccak.keccakF1600 (K.state a k)) i ⦄ := by
  obtain ⟨roomy, h⟩ := K.HOLDS_A_STATE
  rw [kernels.permute_first_of_many, h, bind_ok]
  cases roomy
  · exact permute_first.spec K a
  refine WP.spec_bind (rounds_in_registers_loop.spec K 23 23#usize (by decide) a 0#usize rfl)
    fun b hb ↦ ?_
  refine WP.spec_bind (parities.spec K b) fun c hc ↦ ?_
  refine WP.spec_mono (last_round.spec K b c hc) fun r hr k hk i hi ↦ ?_
  rw [hr k hk i hi, hb k hk, RC_spec 23 (by decide)]
  rfl

end libxmss.Proofs
