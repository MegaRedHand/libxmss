import Libxmss.Code.FunsExternal

/-! # The models of the vector instructions against a CPU

Reads the lines that `../instructions` prints, runs the model of each instruction on the same inputs
and fails if an output differs, if an instruction is unknown or if a model was never run (except with
`--partial`, for a CPU that lacks some instructions). -/

-- Intel's type names start with underscores, which Lean takes for internal names.
set_option linter.internalConstructors false

open Aeneas Aeneas.Std Result
open libxmss core.core_arch

def fromHex (s : String) : ℕ :=
  s.foldl (fun n c ↦ 16 * n + if c.isDigit then c.toNat - 48 else c.toNat - 87) 0

def words (r : Result (Fin w → Std.U64)) : Option (List ℕ) :=
  match r.match with
  | .ok v => some ((List.finRange w).map fun k ↦ (v k).val)
  | _ => none

def v128 (r : Result x86.__m128i) := words (do let x ← r; ok x.lane)
def v256 (r : Result x86.__m256i) := words (do let x ← r; ok x.lane)
def v512 (r : Result x86.__m512i) := words (do let x ← r; ok x.lane)
def signed (r : Result Std.I64) :=
  words (do let x ← r; ok fun (_ : Fin 1) ↦ (⟨x.bv⟩ : Std.U64))

/-- The names of the instructions, to notice one that is never run. -/
def names := ["set", "set1", "add", "andnot", "or", "xor", "sll", "srl", "cvt32", "extract",
  "slli", "srli", "set512", "set1512", "xor512", "sll512", "srl512", "low512", "half512",
  "rol512", "ror512", "ternary512"]

def model (op : String) (n : ℕ) (x : List ℕ) : Option (List ℕ) :=
  let imm : Std.I32 := ⟨BitVec.ofNat _ n⟩
  let word (i : ℕ) : Std.U64 := ⟨BitVec.ofNat _ (x.getD i 0)⟩
  let int (i : ℕ) : Std.I64 := ⟨BitVec.ofNat _ (x.getD i 0)⟩
  let a : x86.__m256i := ⟨fun k ↦ word k⟩
  let b : x86.__m256i := ⟨fun k ↦ word (4 + k)⟩
  let c : x86.__m512i := ⟨fun k ↦ word k⟩
  let d : x86.__m512i := ⟨fun k ↦ word (8 + k)⟩
  match op with
  | "set" => v256 (x86.avx._mm256_set_epi64x (int 0) (int 1) (int 2) (int 3))
  | "set1" => v256 (x86.avx._mm256_set1_epi64x (int 0))
  | "add" => v256 (x86.avx2._mm256_add_epi64 a b)
  | "andnot" => v256 (x86.avx2._mm256_andnot_si256 a b)
  | "or" => v256 (x86.avx2._mm256_or_si256 a b)
  | "xor" => v256 (x86.avx2._mm256_xor_si256 a b)
  | "sll" => v256 (x86.avx2._mm256_sll_epi64 a ⟨fun k ↦ word (4 + k)⟩)
  | "srl" => v256 (x86.avx2._mm256_srl_epi64 a ⟨fun k ↦ word (4 + k)⟩)
  | "slli" => v256 (x86.avx2._mm256_slli_epi64 imm a)
  | "srli" => v256 (x86.avx2._mm256_srli_epi64 imm a)
  | "cvt32" => v128 (x86.sse2._mm_cvtsi32_si128 ⟨BitVec.ofNat _ (x.getD 0 0)⟩)
  | "extract" => signed (x86_64.avx._mm256_extract_epi64 imm a)
  | "set512" => v512 (x86.avx512f._mm512_set_epi64 (int 0) (int 1) (int 2) (int 3) (int 4) (int 5)
      (int 6) (int 7))
  | "set1512" => v512 (x86.avx512f._mm512_set1_epi64 (int 0))
  | "xor512" => v512 (x86.avx512f._mm512_xor_si512 c d)
  | "sll512" => v512 (x86.avx512f._mm512_sll_epi64 c ⟨fun k ↦ word (8 + k)⟩)
  | "srl512" => v512 (x86.avx512f._mm512_srl_epi64 c ⟨fun k ↦ word (8 + k)⟩)
  | "low512" => v256 (x86.avx512f._mm512_castsi512_si256 c)
  | "half512" => v256 (x86.avx512f._mm512_extracti64x4_epi64 imm c)
  | "rol512" => v512 (x86.avx512f._mm512_rol_epi64 imm c)
  | "ror512" => v512 (x86.avx512f._mm512_ror_epi64 imm c)
  | "ternary512" => v512 (x86.avx512f._mm512_ternarylogic_epi64 imm c d ⟨fun k ↦ word (16 + k)⟩)
  | _ => none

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
