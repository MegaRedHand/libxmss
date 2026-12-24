import Mathlib.Tactic.IntervalCases
import Scheme.Keccak

/-! # The specification's Keccak round, written out lane by lane -/

open leanXMSS

namespace libxmss.Proofs

variable (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : UInt64)

theorem rot_zero (x : UInt64) : Keccak.rot x 0 = x := rfl

/-- θ. -/
def theta (a : Model.KeccakState) : Model.KeccakState :=
  let c : Vector UInt64 5 := Vector.ofFn fun x ↦
    Keccak.lane a x ^^^ Keccak.lane a (x + 5) ^^^ Keccak.lane a (x + 10) ^^^
      Keccak.lane a (x + 15) ^^^ Keccak.lane a (x + 20)
  let cAt := fun x ↦ c.toArray.getD x 0
  Vector.ofFn fun i ↦
    Keccak.lane a i ^^^ cAt ((i.val + 4) % 5) ^^^ Keccak.rot (cAt ((i.val + 1) % 5)) 1

/-- ρ and π. -/
def rhoPi (a : Model.KeccakState) : Model.KeccakState :=
  (List.range 25).foldl
    (fun b i ↦ b.setIfInBounds (Keccak.keccakPi i)
      (Keccak.rot (Keccak.lane a i) (Keccak.keccakRho.getD i 0)))
    (Vector.replicate 25 0)

theorem linear_eq (a : Model.KeccakState) : Keccak.linear a = rhoPi (theta a) := rfl

attribute [local irreducible] Keccak.rot

/-- The five column parities. -/
def columns (a : Model.KeccakState) : Vector UInt64 5 := Vector.ofFn fun x ↦
  Keccak.lane a x ^^^ Keccak.lane a (x + 5) ^^^ Keccak.lane a (x + 10) ^^^
    Keccak.lane a (x + 15) ^^^ Keccak.lane a (x + 20)

theorem columns_lanes :
    columns #v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
        a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] =
      #v[a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20,
        a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21,
        a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22,
        a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23,
        a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24] := by
  ext i hi
  simp only [columns, Vector.getElem_ofFn, Keccak.lane]
  interval_cases i <;> simp

theorem theta_eq (a : Model.KeccakState) : theta a = Vector.ofFn fun i ↦
    Keccak.lane a i ^^^ (columns a).toArray.getD ((i.val + 4) % 5) 0 ^^^
      Keccak.rot ((columns a).toArray.getD ((i.val + 1) % 5) 0) 1 := rfl

theorem theta_lanes :
    theta #v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
        a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] =
      #v[a0 ^^^ (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) ^^^ Keccak.rot (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) 1,
        a1 ^^^ (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) ^^^ Keccak.rot (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) 1,
        a2 ^^^ (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) ^^^ Keccak.rot (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) 1,
        a3 ^^^ (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) ^^^ Keccak.rot (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) 1,
        a4 ^^^ (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) ^^^ Keccak.rot (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) 1,
        a5 ^^^ (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) ^^^ Keccak.rot (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) 1,
        a6 ^^^ (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) ^^^ Keccak.rot (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) 1,
        a7 ^^^ (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) ^^^ Keccak.rot (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) 1,
        a8 ^^^ (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) ^^^ Keccak.rot (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) 1,
        a9 ^^^ (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) ^^^ Keccak.rot (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) 1,
        a10 ^^^ (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) ^^^ Keccak.rot (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) 1,
        a11 ^^^ (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) ^^^ Keccak.rot (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) 1,
        a12 ^^^ (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) ^^^ Keccak.rot (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) 1,
        a13 ^^^ (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) ^^^ Keccak.rot (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) 1,
        a14 ^^^ (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) ^^^ Keccak.rot (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) 1,
        a15 ^^^ (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) ^^^ Keccak.rot (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) 1,
        a16 ^^^ (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) ^^^ Keccak.rot (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) 1,
        a17 ^^^ (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) ^^^ Keccak.rot (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) 1,
        a18 ^^^ (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) ^^^ Keccak.rot (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) 1,
        a19 ^^^ (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) ^^^ Keccak.rot (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) 1,
        a20 ^^^ (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) ^^^ Keccak.rot (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) 1,
        a21 ^^^ (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) ^^^ Keccak.rot (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) 1,
        a22 ^^^ (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) ^^^ Keccak.rot (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) 1,
        a23 ^^^ (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) ^^^ Keccak.rot (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) 1,
        a24 ^^^ (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) ^^^ Keccak.rot (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) 1] := by
  rw [theta_eq, columns_lanes]
  ext i hi
  simp only [Vector.getElem_ofFn, Keccak.lane]
  interval_cases i <;> simp

theorem zero_state : (Vector.replicate 25 0 : Model.KeccakState) =
    #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

theorem rhoPi_lanes :
    rhoPi #v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
        a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] =
      #v[Keccak.rot a0 0,
        Keccak.rot a6 44,
        Keccak.rot a12 43,
        Keccak.rot a18 21,
        Keccak.rot a24 14,
        Keccak.rot a3 28,
        Keccak.rot a9 20,
        Keccak.rot a10 3,
        Keccak.rot a16 45,
        Keccak.rot a22 61,
        Keccak.rot a1 1,
        Keccak.rot a7 6,
        Keccak.rot a13 25,
        Keccak.rot a19 8,
        Keccak.rot a20 18,
        Keccak.rot a4 27,
        Keccak.rot a5 36,
        Keccak.rot a11 10,
        Keccak.rot a17 15,
        Keccak.rot a23 56,
        Keccak.rot a2 62,
        Keccak.rot a8 55,
        Keccak.rot a14 39,
        Keccak.rot a15 41,
        Keccak.rot a21 2] := by
  rw [rhoPi, zero_state]
  simp [List.range, List.range.loop, Keccak.lane, Keccak.keccakPi, Keccak.keccakRho,
    Vector.setIfInBounds]

/-- θ, ρ and π, lane by lane. -/
theorem linear_lanes :
    Keccak.linear #v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
        a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] =
      #v[Keccak.rot (a0 ^^^ (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) ^^^ Keccak.rot (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) 1) 0,
        Keccak.rot (a6 ^^^ (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) ^^^ Keccak.rot (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) 1) 44,
        Keccak.rot (a12 ^^^ (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) ^^^ Keccak.rot (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) 1) 43,
        Keccak.rot (a18 ^^^ (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) ^^^ Keccak.rot (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) 1) 21,
        Keccak.rot (a24 ^^^ (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) ^^^ Keccak.rot (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) 1) 14,
        Keccak.rot (a3 ^^^ (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) ^^^ Keccak.rot (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) 1) 28,
        Keccak.rot (a9 ^^^ (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) ^^^ Keccak.rot (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) 1) 20,
        Keccak.rot (a10 ^^^ (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) ^^^ Keccak.rot (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) 1) 3,
        Keccak.rot (a16 ^^^ (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) ^^^ Keccak.rot (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) 1) 45,
        Keccak.rot (a22 ^^^ (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) ^^^ Keccak.rot (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) 1) 61,
        Keccak.rot (a1 ^^^ (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) ^^^ Keccak.rot (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) 1) 1,
        Keccak.rot (a7 ^^^ (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) ^^^ Keccak.rot (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) 1) 6,
        Keccak.rot (a13 ^^^ (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) ^^^ Keccak.rot (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) 1) 25,
        Keccak.rot (a19 ^^^ (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) ^^^ Keccak.rot (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) 1) 8,
        Keccak.rot (a20 ^^^ (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) ^^^ Keccak.rot (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) 1) 18,
        Keccak.rot (a4 ^^^ (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) ^^^ Keccak.rot (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) 1) 27,
        Keccak.rot (a5 ^^^ (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) ^^^ Keccak.rot (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) 1) 36,
        Keccak.rot (a11 ^^^ (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) ^^^ Keccak.rot (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) 1) 10,
        Keccak.rot (a17 ^^^ (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) ^^^ Keccak.rot (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) 1) 15,
        Keccak.rot (a23 ^^^ (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) ^^^ Keccak.rot (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) 1) 56,
        Keccak.rot (a2 ^^^ (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) ^^^ Keccak.rot (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) 1) 62,
        Keccak.rot (a8 ^^^ (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) ^^^ Keccak.rot (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) 1) 55,
        Keccak.rot (a14 ^^^ (a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23) ^^^ Keccak.rot (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) 1) 39,
        Keccak.rot (a15 ^^^ (a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24) ^^^ Keccak.rot (a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21) 1) 41,
        Keccak.rot (a21 ^^^ (a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20) ^^^ Keccak.rot (a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22) 1) 2] := by
  rw [linear_eq, theta_lanes, rhoPi_lanes]

/-- χ and ι. -/
def chi (b : Model.KeccakState) (rc : UInt64) : Model.KeccakState :=
  let a : Model.KeccakState := Vector.ofFn fun i ↦
    Keccak.lane b i ^^^ (~~~ Keccak.lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
      Keccak.lane b (i.val - i.val % 5 + (i.val + 2) % 5))
  a.setIfInBounds 0 (Keccak.lane a 0 ^^^ rc)

theorem round_eq (a : Model.KeccakState) (rc : UInt64) :
    Keccak.round a rc = chi (Keccak.linear a) rc := rfl

theorem chi_lanes (rc : UInt64) :
    chi #v[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
        a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24] rc =
      #v[a0 ^^^ (~~~a1 &&& a2) ^^^ rc,
        a1 ^^^ (~~~a2 &&& a3),
        a2 ^^^ (~~~a3 &&& a4),
        a3 ^^^ (~~~a4 &&& a0),
        a4 ^^^ (~~~a0 &&& a1),
        a5 ^^^ (~~~a6 &&& a7),
        a6 ^^^ (~~~a7 &&& a8),
        a7 ^^^ (~~~a8 &&& a9),
        a8 ^^^ (~~~a9 &&& a5),
        a9 ^^^ (~~~a5 &&& a6),
        a10 ^^^ (~~~a11 &&& a12),
        a11 ^^^ (~~~a12 &&& a13),
        a12 ^^^ (~~~a13 &&& a14),
        a13 ^^^ (~~~a14 &&& a10),
        a14 ^^^ (~~~a10 &&& a11),
        a15 ^^^ (~~~a16 &&& a17),
        a16 ^^^ (~~~a17 &&& a18),
        a17 ^^^ (~~~a18 &&& a19),
        a18 ^^^ (~~~a19 &&& a15),
        a19 ^^^ (~~~a15 &&& a16),
        a20 ^^^ (~~~a21 &&& a22),
        a21 ^^^ (~~~a22 &&& a23),
        a22 ^^^ (~~~a23 &&& a24),
        a23 ^^^ (~~~a24 &&& a20),
        a24 ^^^ (~~~a20 &&& a21)] := by
  ext i hi
  simp only [chi, Vector.getElem_setIfInBounds, Keccak.lane, Vector.getElem_ofFn]
  interval_cases i <;> simp

end libxmss.Proofs
