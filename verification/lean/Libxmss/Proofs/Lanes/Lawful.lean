import Libxmss.Proofs.Keccak.State
import Libxmss.Proofs.Run

/-! # Kernels: what a `Lane` must do

`Lawful L` says that each operation of the kernel `L` does the same thing to every lane. The engine's
theorems hold for every lawful kernel. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

/-- The kernel `L` works on `width` lanes, each on its own. -/
structure Lawful {S : Type} (L : kernels.Lane S) where
  width : ℕ
  /-- 1, 2, 4 or 8 lanes. -/
  width_dvd : width ∣ 8
  WIDTH : L.WIDTH ⦃ w => w.val = width ⦄
  /-- It chooses between two ways to do the same. -/
  HOLDS_A_STATE : ∃ b, L.HOLDS_A_STATE = ok b
  /-- Lane `k` of a register, for `k < width`. -/
  lane : S → ℕ → UInt64
  splat (x : Std.U64) : L.splat x ⦃ r => ∀ k < width, lane r k = word x ⦄
  load (x : Slice Std.U64) (i : Std.Usize) (h : i.val + width ≤ x.length) :
    L.load x i ⦃ r => ∀ k < width, lane r k = word (x.val[i.val + k]!) ⦄
  get (a : S) (k : Std.Usize) (h : k.val < width) : L.get a k ⦃ r => word r = lane a k.val ⦄
  shl (a : S) (n : Std.U32) (h : n.val < 64) :
    L.shl a n ⦃ r => ∀ k < width, lane r k = lane a k <<< n.val.toUInt64 ⦄
  shr (a : S) (n : Std.U32) (h : n.val < 64) :
    L.shr a n ⦃ r => ∀ k < width, lane r k = lane a k >>> n.val.toUInt64 ⦄
  xor (a b : S) : L.xor a b ⦃ r => ∀ k < width, lane r k = lane a k ^^^ lane b k ⦄
  xor3 (a b c : S) :
    L.xor3 a b c ⦃ r => ∀ k < width, lane r k = lane a k ^^^ lane b k ^^^ lane c k ⦄
  xor_rotated (a b : S) :
    L.xor_rotated a b ⦃ r => ∀ k < width, lane r k = lane a k ^^^ Keccak.rot (lane b k) 1 ⦄
  xor_rotate (l r : Std.I32) (n : ℕ) (hl : l.val = n) (hr : r.val = 64 - n) (h0 : 0 < n)
    (h : n < 64) (a b : S) :
    L.xor_rotate l r a b ⦃ x => ∀ k < width, lane x k = Keccak.rot (lane a k ^^^ lane b k) n ⦄
  chi (a b c : S) :
    L.chi a b c ⦃ r => ∀ k < width, lane r k = lane a k ^^^ (~~~lane b k &&& lane c k) ⦄

/-- The hash value in three words: 20 bytes, little-endian. -/
def valueBytes (x y z : UInt64) : Bytes :=
  Keccak.wordBytes x ++ Keccak.wordBytes y ++ (Keccak.wordBytes z).take 4

/-- The words `w` hold the hash value `h`. -/
def Holds (w : Array Std.U64 3#usize) (h : Bytes) : Prop :=
  h = valueBytes (word w.val[0]!) (word w.val[1]!) (word w.val[2]!) ∧ w.val[2]!.val < 2 ^ 32

/-- Lane `k` of the registers `v` holds the hash value `h`. -/
def Lawful.Holds {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L) (v : Array S 3#usize)
    (k : ℕ) (h : Bytes) : Prop :=
  h = valueBytes (K.lane v.val[0]! k) (K.lane v.val[1]! k) (K.lane v.val[2]! k) ∧
    (K.lane v.val[2]! k).toNat < 2 ^ 32

end libxmss.Proofs
