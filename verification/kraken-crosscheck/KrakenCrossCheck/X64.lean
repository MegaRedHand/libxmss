module

public import KrakenCrossCheck.Lanes
public import Libxmss.Code.Lanes64

@[expose] public section

/-! # Our models of the x86-64 vector instructions are Kraken's

`Libxmss/Code/Lanes64.lean` says by hand what the instructions of the AVX2 and AVX-512 kernels
compute, and the proofs trust it. [Kraken](https://github.com/AeneasVerif/kraken) has a semantics of
x86-64, written independently and tested against CPUs. Here the two are proven to be the same
function, for every input:

| ours | instruction | the kernels use it in |
|---|---|---|
| `add` | `vpaddq` | AVX2 |
| `or`, `andnot` | `vpor`, `vpandn` | AVX2 |
| `xor` | `vpxor`, `vpxorq` | AVX2, AVX-512 |
| `sll`, `srl` | `vpsllq`, `vpsrlq` by an immediate | AVX2 |
| `sllBy`, `srlBy` | `vpsllq`, `vpsrlq` by a register | AVX2, AVX-512 |
| `ror` | `vprorq` | AVX-512 |
| `ternary` | `vpternlogq` | AVX-512 |
| `movd` | `vmovd` | AVX2, AVX-512 |

An `_eq` theorem compares the two definitions. An `_interp` theorem runs the instruction in Kraken's
interpreter: it writes our value to the destination register, with zeros above it, and changes
nothing else. Both hold at every width `w`, of which `.W256` is AVX2 and `.W512` is AVX-512, and for
every shift count, of 64 and more too. The operands are registers: the models have no memory.

Not covered, as Kraken does not have them: `rol` (`vprolq`), and the intrinsics of
`FunsExternal.lean` that only move lanes (set, set1, cast, extract). That the compiler emits these
instructions for the intrinsics is not covered either. -/

namespace KrakenCrossCheck
open Kraken Kraken.X64

/-! ## A register as 64-bit lanes, and as its bits -/

/-- The bits of a register: lane 0 is the lowest 64. -/
def toBits (w : AvxWidth) (v : Lanes64.Reg (w.bits / 64)) : BitVec w.bits := BitVec.ofLanes w .W64 v

/-- The lanes of a register's bits. -/
def ofBits {w : AvxWidth} (x : BitVec w.bits) : Lanes64.Reg (w.bits / 64) := lane x

variable {w : AvxWidth}

theorem lane_toBits (v : Lanes64.Reg (w.bits / 64)) (k : Fin (w.bits / 64)) :
    lane (toBits w v) k = v k :=
  lane_ofLanes _ _ k

/-- The bridge loses nothing. -/
theorem toBits_ofBits (x : BitVec w.bits) : toBits w (ofBits x) = x := ext_lanes (lane_toBits _)

theorem ofBits_toBits (v : Lanes64.Reg (w.bits / 64)) : ofBits (toBits w v) = v :=
  funext (lane_toBits v)

/-! ## The same functions -/

section Functions
variable (a b c : Lanes64.Reg (w.bits / 64))

theorem add_eq (h : LaneWidth.W64.bits < w.bits) :
    toBits w (Lanes64.add a b) = BitVec.packedBinOp .W64 (· + ·) (toBits w a) (toBits w b) h :=
  ext_lanes fun k ↦ by simp only [lane_toBits, lane_packedBinOp, Lanes64.add]

theorem xor_eq : toBits w (Lanes64.xor a b) = toBits w a ^^^ toBits w b :=
  ext_lanes fun k ↦ by simp only [lane_toBits, lane_xor, Lanes64.xor]

theorem or_eq : toBits w (Lanes64.or a b) = toBits w a ||| toBits w b :=
  ext_lanes fun k ↦ by simp only [lane_toBits, lane_or, Lanes64.or]

theorem andnot_eq : toBits w (Lanes64.andnot a b) = ~~~toBits w a &&& toBits w b :=
  ext_lanes fun k ↦ by simp only [lane_toBits, lane_andnot, Lanes64.andnot]

theorem sll_eq (n : Nat) (h : LaneWidth.W64.bits < w.bits) :
    toBits w (Lanes64.sll a n) =
      (toBits w a).mapLanes .W64 (fun x ↦ if n < Width.W64.bits then x <<< n else 0) h :=
  ext_lanes fun k ↦ by rw [lane_toBits, lane_mapLanes, lane_toBits]; rfl

theorem srl_eq (n : Nat) (h : LaneWidth.W64.bits < w.bits) :
    toBits w (Lanes64.srl a n) =
      (toBits w a).mapLanes .W64 (fun x ↦ if n < Width.W64.bits then x >>> n else 0) h :=
  ext_lanes fun k ↦ by rw [lane_toBits, lane_mapLanes, lane_toBits]; rfl

/-- The count in a register is the low 64 bits of its 128. -/
theorem count_eq (n : Lanes64.Reg 2) : ((toBits .W128 n).take 64).toNat = (n 0).toNat :=
  congrArg BitVec.toNat (lane_toBits (w := .W128) n (0 : Fin 2))

theorem ror_eq (n : Nat) (h : LaneWidth.W64.bits < w.bits) :
    toBits w (Lanes64.ror a n) =
      (toBits w a).mapLanes .W64 (·.rotateRight (n % Width.W64.bits)) h :=
  ext_lanes fun k ↦ by
    rw [lane_toBits, lane_mapLanes, lane_toBits]
    exact (BitVec.rotateRight_mod_eq_rotateRight).symm

theorem getLsbD_ofBits (f : Fin 64 → Bool) (i : Nat) (hi : i < 64) :
    (Lanes64.ofBits f).getLsbD i = f ⟨i, hi⟩ :=
  BitVec.iunfoldr_getLsbD (fun _ ↦ ()) ⟨i, hi⟩ fun _ ↦ rfl

theorem ternary_eq (imm : BitVec 8) :
    toBits w (Lanes64.ternary imm.toNat a b c) =
      BitVec.ternaryLogic (toBits w a) (toBits w b) (toBits w c) imm :=
  ext_lanes fun k ↦ BitVec.eq_of_getLsbD_eq fun i hi ↦ by
    have : 64 * k.val + i < w.bits := by have := bits_eq w; omega
    rw [lane_toBits, getLsbD_lane _ _ _ hi, getLsbD_ternaryLogic _ _ _ _ _ this]
    simp only [← getLsbD_lane _ _ _ hi, lane_toBits]
    exact getLsbD_ofBits _ i hi

theorem movd_eq (x : BitVec 32) : toBits .W128 (Lanes64.movd x) = x.zeroExtend 128 :=
  ext_lanes fun k ↦ BitVec.eq_of_getLsbD_eq fun i hi ↦ by
    rw [lane_toBits, getLsbD_lane _ _ _ hi, Lanes64.movd]
    have : AvxWidth.W128.bits = 128 := rfl
    match k with
    | ⟨0, _⟩ => simp [hi]; omega
    | ⟨1, _⟩ =>
      change (0#64).getLsbD i = _
      simp
      exact fun _ ↦ BitVec.getLsbD_of_ge x _ (by omega)

end Functions

/-! ## The same instructions

`d` is the destination, and `x`, `y` and `z` the sources, in the order of Kraken's syntax. -/

/-- The lanes of a register of the machine. -/
def read (s : MachineData) (r : AvxReg w) : Lanes64.Reg (w.bits / 64) := ofBits (s.zmms.get r)

/-- The machine with these lanes in a register. -/
def write (s : MachineData) (r : AvxReg w) (v : Lanes64.Reg (w.bits / 64)) : MachineData :=
  s.setAvxReg r (toBits w v)

/-- An immediate operand, as the intrinsics have it. Kraken reads its low 8 bits, and so
does `Lanes64.imm8`. -/
def immediate (i : BitVec 32) : ConstExpr := .int64 (Int64.ofBitVec (i.signExtend 64))

section Instructions
variable [Labels] [AddressSize] (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects)
  (d x y z : AvxReg w) (n : AvxReg .W128) (i : BitVec 32)

omit [AddressSize] in
theorem immediate_eq :
    (((immediate i).interp! p).toBitVec.take 8).toNat = Lanes64.imm8 i := by
  refine congrArg BitVec.toNat (?_ : (i.signExtend 64).take 8 = i.setWidth 8)
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h1 : j < 64 := by omega
  have h2 : j < 32 := by omega
  simp [BitVec.take, BitVec.getElem_signExtend, hj, h1, h2]

theorem add_interp :
    (AvxOperation.vpadd .W64 (.avx d) (.avx x) (.avx y)).interp p s next =
      next (write s d (Lanes64.add (read s x) (read s y))) := by
  simp only [write, read, add_eq _ _ (Width.toLaneWidth_bits_lt .W64 w), toBits_ofBits]; rfl

theorem xor_interp :
    (AvxOperation.vpxor (.avx d) (.avx x) (.avx y)).interp p s next =
      next (write s d (Lanes64.xor (read s x) (read s y))) := by
  simp only [write, read, xor_eq, toBits_ofBits]; rfl

theorem or_interp :
    (AvxOperation.vpor (.avx d) (.avx x) (.avx y)).interp p s next =
      next (write s d (Lanes64.or (read s x) (read s y))) := by
  simp only [write, read, or_eq, toBits_ofBits]; rfl

theorem andnot_interp :
    (AvxOperation.vpandn (.avx d) (.avx x) (.avx y)).interp p s next =
      next (write s d (Lanes64.andnot (read s x) (read s y))) := by
  simp only [write, read, andnot_eq, toBits_ofBits]; rfl

theorem sll_interp :
    (AvxOperation.vpsll .W64 (.avx d) (.avx x) (.imm8 (immediate i))).interp p s next =
      next (write s d (Lanes64.sll (read s x) (Lanes64.imm8 i))) := by
  simp only [write, read, sll_eq _ _ (Width.toLaneWidth_bits_lt .W64 w), toBits_ofBits,
    ← immediate_eq p]; rfl

theorem srl_interp :
    (AvxOperation.vpsrl .W64 (.avx d) (.avx x) (.imm8 (immediate i))).interp p s next =
      next (write s d (Lanes64.srl (read s x) (Lanes64.imm8 i))) := by
  simp only [write, read, srl_eq _ _ (Width.toLaneWidth_bits_lt .W64 w), toBits_ofBits,
    ← immediate_eq p]; rfl

theorem sllBy_interp :
    (AvxOperation.vpsll .W64 (.avx d) (.avx x) (.regOrMem (.avx n))).interp p s next =
      next (write s d (Lanes64.sllBy (read s x) (read s n))) := by
  simp only [write, read, Lanes64.sllBy, sll_eq _ _ (Width.toLaneWidth_bits_lt .W64 w),
    toBits_ofBits]; rfl

theorem srlBy_interp :
    (AvxOperation.vpsrl .W64 (.avx d) (.avx x) (.regOrMem (.avx n))).interp p s next =
      next (write s d (Lanes64.srlBy (read s x) (read s n))) := by
  simp only [write, read, Lanes64.srlBy, srl_eq _ _ (Width.toLaneWidth_bits_lt .W64 w),
    toBits_ofBits]; rfl

theorem ror_interp :
    (AvxOperation.vpror .W64 (.avx d) (.avx x) (immediate i)).interp p s next =
      next (write s d (Lanes64.ror (read s x) (Lanes64.imm8 i))) := by
  simp only [write, read, ror_eq _ _ (Width.toLaneWidth_bits_lt .W64 w), toBits_ofBits,
    ← immediate_eq p]; rfl

/-- The destination is the first operand, as in the intrinsic. -/
theorem ternary_interp :
    (AvxOperation.vpternlog .W64 (.avx d) (.avx y) (.avx z) (immediate i)).interp p s next =
      next (write s d (Lanes64.ternary (Lanes64.imm8 i) (read s d) (read s y) (read s z))) := by
  simp only [write, read, ← immediate_eq p, ternary_eq, toBits_ofBits]; rfl

theorem movd_interp (r : Reg .W32) :
    (AvxOperation.vmovIn .W32 n (.reg r)).interp p s next =
      next (write s n (Lanes64.movd (s.regs.get r))) := by
  simp only [write, movd_eq]; rfl

end Instructions
end KrakenCrossCheck
