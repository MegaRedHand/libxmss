module

public import Kraken.X64.Semantics

@[expose] public section

/-! # What Kraken's functions on vectors compute, lane by lane

Nothing here mentions libxmss. The registers have 128, 256 or 512 bits, and the lanes 64. -/

namespace KrakenCrossCheck
open Kraken.X64

/-- Lane `k` of 64 bits, lane 0 the lowest. -/
def lane {w : AvxWidth} (x : BitVec w.bits) (k : Fin (w.bits / 64)) : BitVec 64 :=
  x.extractLsb' (64 * k) 64

theorem bits_eq (w : AvxWidth) : w.bits = 64 * (w.bits / 64) := by cases w <;> rfl

theorem getLsbD_lane {w : AvxWidth} (x : BitVec w.bits) (k : Fin (w.bits / 64)) (i : Nat)
    (hi : i < 64) : (lane x k).getLsbD i = x.getLsbD (64 * k + i) := by
  simp [lane, hi]

/-- Two registers with the same lanes are equal. -/
theorem ext_lanes {w : AvxWidth} {x y : BitVec w.bits} (h : ∀ k, lane x k = lane y k) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := bits_eq w
  have := congrArg (·.getLsbD (i % 64)) (h ⟨i / 64, by omega⟩)
  simp only [getLsbD_lane _ _ _ (Nat.mod_lt i (by decide : 64 > 0)), Nat.div_add_mod] at this
  exact this

theorem lane_ofLanes {w : AvxWidth} (f : Fin (w.bits / 64) → BitVec 64)
    (h : LaneWidth.W64.bits ≤ w.bits) (k : Fin (w.bits / 64)) :
    lane (BitVec.ofLanes w .W64 f h) k = f k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk := k.isLt
  have h1 : (64 * k.val + i) / 64 = k := by omega
  have h2 : (64 * k.val + i) % 64 = i := by omega
  have h3 : 64 * k.val + i < 64 * (w.bits / 64) := by omega
  have h4 : w.bits / 64 - 1 - (w.bits / 64 - 1 - k.val) = k := by omega
  have h5 : w.bits / 64 - 1 - k.val < w.bits / 64 := by omega
  rw [getLsbD_lane _ _ _ hi, BitVec.ofLanes, BitVec.getLsbD_cast, BitVec.getLsbD_flattenList]
  simp [h1, h2, h3, h4, h5]

theorem Tuple.get_ofFn {α : Type} : ∀ {n : Nat} (f : Fin n → α) (i : Fin n),
    (Tuple.ofFn f).get i = f i
  | 0, _, i => i.elim0
  | 1, f, i => by rw [Fin.fin_one_eq_zero i]; rfl
  | _ + 2, _, ⟨0, _⟩ => rfl
  | n + 2, f, ⟨i + 1, h⟩ =>
    Tuple.get_ofFn (n := n + 1) (fun i ↦ f i.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem Lanes.get_ofFn {w : AvxWidth} (f : Fin (w.bits / 64) → BitVec 64)
    (h : LaneWidth.W64.bits < w.bits) (k : Fin (w.bits / 64)) :
    (Lanes.ofFn .W64 w f h).get k = f k := by
  cases w <;> exact Tuple.get_ofFn _ _

theorem get_toLanes {w : AvxWidth} (x : BitVec w.bits) (h : LaneWidth.W64.bits < w.bits)
    (k : Fin (w.bits / 64)) : (x.toLanes .W64 h).get k = lane x k :=
  Lanes.get_ofFn _ h k

theorem lane_toBitVec {w : AvxWidth} (l : Lanes .W64 w) (k : Fin (w.bits / 64)) :
    lane l.toBitVec k = l.get k :=
  lane_ofLanes _ _ k

theorem lane_mapLanes {w : AvxWidth} (f : BitVec 64 → BitVec 64) (x : BitVec w.bits)
    (h : LaneWidth.W64.bits < w.bits) (k : Fin (w.bits / 64)) :
    lane (x.mapLanes .W64 f h) k = f (lane x k) :=
  (lane_toBitVec _ k).trans <| (Lanes.get_ofFn _ _ k).trans <| congrArg f (get_toLanes x h k)

theorem lane_packedBinOp {w : AvxWidth} (op : BitVec 64 → BitVec 64 → BitVec 64)
    (x y : BitVec w.bits) (h : LaneWidth.W64.bits < w.bits) (k : Fin (w.bits / 64)) :
    lane (BitVec.packedBinOp .W64 op x y h) k = op (lane x k) (lane y k) :=
  (lane_toBitVec _ k).trans <| (Lanes.get_ofFn _ _ k).trans <|
    congr (congrArg op (get_toLanes x h k)) (get_toLanes y h k)

/-! Bitwise operations act on each lane. -/

section Bitwise
variable {w : AvxWidth} (x y : BitVec w.bits) (k : Fin (w.bits / 64))

theorem lane_xor : lane (x ^^^ y) k = lane x k ^^^ lane y k :=
  BitVec.eq_of_getLsbD_eq fun i hi ↦ by simp only [getLsbD_lane _ _ _ hi, BitVec.getLsbD_xor]

theorem lane_or : lane (x ||| y) k = lane x k ||| lane y k :=
  BitVec.eq_of_getLsbD_eq fun i hi ↦ by simp only [getLsbD_lane _ _ _ hi, BitVec.getLsbD_or]

theorem lane_andnot : lane (~~~x &&& y) k = ~~~lane x k &&& lane y k :=
  BitVec.eq_of_getLsbD_eq fun i hi ↦ by
    have : 64 * k.val + i < w.bits := by have := bits_eq w; omega
    simp only [getLsbD_lane _ _ _ hi, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, this]

end Bitwise

theorem getLsbD_step {w : Nat} (acc x : BitVec w) (p : Bool) (i : Nat) :
    (if p = true then acc ||| x else acc).getLsbD i = (acc.getLsbD i || (p && x.getLsbD i)) := by
  cases p <;> simp

/-- The bits of the three operands choose a bit of the immediate: the first operand's is the highest
of the index. -/
theorem getLsbD_ternaryLogic {w : Nat} (a b c : BitVec w) (imm : BitVec 8) (i : Nat) (hi : i < w) :
    (BitVec.ternaryLogic a b c imm).getLsbD i =
      imm.getLsbD (4 * (a.getLsbD i).toNat + 2 * (b.getLsbD i).toNat + (c.getLsbD i).toNat) := by
  have pick (p : Bool) (v : BitVec w) :
      (if p = true then v else ~~~v).getLsbD i = (p == v.getLsbD i) := by
    cases p <;> cases h : v.getLsbD i <;> simp_all
  simp only [BitVec.ternaryLogic, List.range, List.range.loop, List.foldl, getLsbD_step,
    BitVec.getLsbD_and, pick, BitVec.getLsbD_zero]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> simp

end KrakenCrossCheck
