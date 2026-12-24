import Libxmss.Code.FunsExternal

/-! # The models of the vector instructions against a CPU

Reads the lines that `../instructions` prints, runs the model of each instruction on the same inputs
and fails if an output differs, if an instruction is unknown or if a model was never run (except with
`--partial`, for a CPU that lacks some instructions). -/

open Aeneas Aeneas.Std Result
open libxmss core.core_arch

def fromHex (s : String) : ℕ :=
  s.foldl (fun n c ↦ 16 * n + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0

abbrev Vec := arm_shared.neon.uint64x2_t

def vec (x y : ℕ) : Vec := ⟨⟨BitVec.ofNat _ x⟩, ⟨BitVec.ofNat _ y⟩⟩

def out (r : Result Vec) : Option (List ℕ) :=
  match r.match with
  | .ok v => some [v.lane0.val, v.lane1.val]
  | _ => none

/-- The names of the instructions, to notice one that is never run. -/
def names := ["bcax", "eor3", "rax1", "eor", "create", "combine", "dup", "dups", "get", "ushl", "xar"]

def model (op : String) (n : ℕ) (x : List ℕ) : Option (List ℕ) :=
  let imm : Std.I32 := ⟨BitVec.ofNat _ n⟩
  let word (n : ℕ) : Std.U64 := ⟨BitVec.ofNat _ n⟩
  match op, x with
  | "bcax", [a, b, c, d, e, f] =>
    out (aarch64.neon.generated.vbcaxq_u64 (vec a b) (vec c d) (vec e f))
  | "eor3", [a, b, c, d, e, f] =>
    out (aarch64.neon.generated.veor3q_u64 (vec a b) (vec c d) (vec e f))
  | "rax1", [a, b, c, d] => out (aarch64.neon.generated.vrax1q_u64 (vec a b) (vec c d))
  | "xar", [a, b, c, d] => out (aarch64.neon.generated.vxarq_u64 imm (vec a b) (vec c d))
  | "eor", [a, b, c, d] => out (arm_shared.neon.generated.veorq_u64 (vec a b) (vec c d))
  | "create", [a] =>
    match (arm_shared.neon.generated.vcreate_u64 (word a)).match with
    | .ok v => some [v.lane0.val]
    | _ => none
  | "combine", [a, b] => out (arm_shared.neon.generated.vcombine_u64 ⟨word a⟩ ⟨word b⟩)
  | "dup", [a] => out (arm_shared.neon.generated.vdupq_n_u64 (word a))
  | "dups", [a] =>
    match (arm_shared.neon.generated.vdupq_n_s64 ⟨BitVec.ofNat _ a⟩).match with
    | .ok v => some [v.lane0.bv.toNat, v.lane1.bv.toNat]
    | _ => none
  | "get", [a, b] =>
    match (arm_shared.neon.generated.vgetq_lane_u64 imm (vec a b)).match with
    | .ok r => some [r.val]
    | _ => none
  | "ushl", [a, b, c, d] =>
    out (arm_shared.neon.generated.vshlq_u64 (vec a b)
      ⟨⟨BitVec.ofNat _ c⟩, ⟨BitVec.ofNat _ d⟩⟩)
  | _, _ => none

def main (args : List String) : IO UInt32 := do
  let stdin ← IO.getStdin
  let mut seen : List String := []
  let mut count := 0
  let mut line ← stdin.getLine
  while line ≠ "" do
    let parts := (line.trimAscii.toString.splitOn " ").filter (· ≠ "")
    let op := parts.headD ""
    let n := (parts.getD 1 "-").toNat?.getD 0
    let rest := parts.drop 2
    let inputs := (rest.takeWhile (· ≠ "=")).map fromHex
    let outputs := (rest.dropWhile (· ≠ "=")).drop 1 |>.map fromHex
    if model op n inputs ≠ some outputs then
      IO.eprintln s!"the model differs from the CPU: {line}"
      return 1
    unless seen.contains op do seen := op :: seen
    count := count + 1
    line ← stdin.getLine
  let missing := names.filter fun op ↦ !seen.contains op
  unless missing.isEmpty do
    IO.eprintln s!"NOT RUN on this CPU: {missing}"
    unless args.contains "--partial" do return 1
  IO.println s!"{count} runs of {seen.length} instructions agree with the CPU"
  return 0
