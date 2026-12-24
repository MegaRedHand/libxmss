module

/-! # The x86-64 vector instructions, as functions of 64-bit lanes

Written by hand: part of what is trusted. `FunsExternal.lean` gives these functions to the kernels.

This file imports nothing, so that two toolchains can compile it: the one of the proofs, and the one
of Kraken, whose semantics of x86-64 `../kraken-crosscheck` compares it with. -/

@[expose] public section

namespace Lanes64

/-- A register of `n` 64-bit lanes, lane 0 first. -/
abbrev Reg (n : Nat) := Fin n → BitVec 64

variable {n : Nat}

/-- An immediate operand: its low 8 bits. -/
def imm8 (i : BitVec 32) : Nat := (i.setWidth 8).toNat

/-- VPADDQ. -/
def add (a b : Reg n) : Reg n := fun k ↦ a k + b k

/-- VPXOR, VPXORQ. -/
def xor (a b : Reg n) : Reg n := fun k ↦ a k ^^^ b k

/-- VPOR. -/
def or (a b : Reg n) : Reg n := fun k ↦ a k ||| b k

/-- VPANDN: the first operand is the negated one. -/
def andnot (a b : Reg n) : Reg n := fun k ↦ ~~~a k &&& b k

/-- VPSLLQ by an immediate: 0 from 64 on. -/
def sll (a : Reg n) (count : Nat) : Reg n := fun k ↦ if count < 64 then a k <<< count else 0#64

/-- VPSRLQ by an immediate: 0 from 64 on. -/
def srl (a : Reg n) (count : Nat) : Reg n := fun k ↦ if count < 64 then a k >>> count else 0#64

/-- VPSLLQ by a register: the count is its low lane, all 64 bits of it. -/
def sllBy (a : Reg n) (count : Reg 2) : Reg n := sll a (count 0).toNat

/-- VPSRLQ by a register: the count is its low lane, all 64 bits of it. -/
def srlBy (a : Reg n) (count : Reg 2) : Reg n := srl a (count 0).toNat

/-- VPROLQ: the count is modulo 64. -/
def rol (a : Reg n) (count : Nat) : Reg n := fun k ↦ (a k).rotateLeft count

/-- VPRORQ: the count is modulo 64. -/
def ror (a : Reg n) (count : Nat) : Reg n := fun k ↦ (a k).rotateRight count

/-- The 64 bits `f 0` to `f 63`, the lowest first. -/
def ofBits (f : Fin 64 → Bool) : BitVec 64 := (BitVec.iunfoldr (fun i _ ↦ ((), f i)) ()).2

/-- VPTERNLOGQ: the bits of `a`, `b` and `c` at a position, `a` the highest, choose the bit of
`table` that goes there. -/
def ternary (table : Nat) (a b c : Reg n) : Reg n := fun k ↦ ofBits fun i ↦ table.testBit
  (4 * ((a k).getLsbD i).toNat + 2 * ((b k).getLsbD i).toNat + ((c k).getLsbD i).toNat)

/-- VMOVD: 32 bits, and zeros above. -/
def movd (x : BitVec 32) : Reg 2 := fun k ↦ if k = 0 then x.setWidth 64 else 0#64

end Lanes64
