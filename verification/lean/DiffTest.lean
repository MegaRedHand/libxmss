import Libxmss.Proofs.Run

/-!
# Differential test: the model and the specification, executed

Reads lines `<function> <hex> …` from stdin and prints for each one `<model>\t<specification>`: what
the Aeneas model of the Rust code returns, and what the specification does. Bytes are in hex,
and `-` stands for no bytes and for a refusal. `../difftest` makes the inputs, runs this file and
compares both answers with the ones of the compiled Rust.

Lean interprets this file. Compiling it means compiling the part of Mathlib that Aeneas and the
specification import, thousands of files, to save about six minutes.
-/

open Aeneas Aeneas.Std Result
open libxmss libxmss.Proofs
open leanXMSS leanXMSS.Model

/-! ## Bytes -/

def digit (c : Char) : ℕ :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def parse (hex : String) : List UInt8 :=
  let rec go : List Char → List UInt8
    | a :: b :: rest => (16 * digit a + digit b).toUInt8 :: go rest
    | _ => []
  if hex = "-" then [] else go hex.toList

def print (x : List UInt8) : String :=
  let hex (n : ℕ) : Char := Nat.digitChar n
  if x.isEmpty then "-" else
    String.ofList (x.flatMap fun b ↦ [hex (b.toNat / 16), hex (b.toNat % 16)])

/-- The value of a state's or a word's bytes, little-endian. -/
def fromLe (x : List UInt8) : ℕ := x.foldr (fun b n ↦ b.toNat + 256 * n) 0

/-! ## The model -/

def u8 (b : UInt8) : Std.U8 := ⟨b.toBitVec⟩

def slice (x : List UInt8) : Result (Slice Std.U8) :=
  if h : (x.map u8).length ≤ Usize.max then ok (Slice.from (x.map u8) h) else .fail .panic

def array (n : Std.Usize) (x : List UInt8) : Result (Std.Array Std.U8 n) :=
  if h : (x.map u8).length = n.val then ok (Std.Array.from (x.map u8) h) else .fail .panic

def u32 (n : ℕ) : Std.U32 := ⟨BitVec.ofNat _ n⟩

/-- What the model returned: a panic is not an answer of the Rust, so it never matches. -/
def answer (r : Result String) : String :=
  match r.match with
  | .ok x => x
  | .vis _ _ => "PANIC"
  | .div => "DIVERGES"

def modelKeccakF (x : List UInt8) : Result String := do
  let lanes := (x.toChunks 8).map fun lane ↦ (⟨BitVec.ofNat _ (fromLe lane)⟩ : Std.U64)
  if h : lanes.length = (25#usize).val then
    let out ← keccak.keccak_f (Std.Array.from lanes h)
    ok (print (out.val.flatMap fun lane ↦ Keccak.wordBytes ⟨lane.bv⟩))
  else .fail .panic

/-- Absorbs `x`, then `y`. -/
def absorbed (x y : List UInt8) : Result sponge.Sponge := do
  let x ← slice x
  let y ← slice y
  let s ← sponge.Sponge.new
  let s ← s.absorb x
  s.absorb y

def modelKeccak256 (x y : List UInt8) : Result String := do
  let s ← absorbed x y
  let out ← s.keccak256 32#usize
  ok (print (bytes out.val))

def modelShake256 (x y : List UInt8) : Result String := do
  let s ← absorbed x y
  let out ← s.shake256 300#usize
  ok (print (bytes out.val))

def modelVerify (pk m signature : List UInt8) : Result String := do
  let pk ← slice pk
  let m ← slice m
  let signature ← slice signature
  let valid ← scheme.verify pk m signature
  ok (toString valid)

/-- The public key and the signature, `-` if either is refused. -/
def modelSign (seed : List UInt8) (b e : ℕ) (m : List UInt8) : Result String := do
  let seed ← array _ seed
  let m ← array _ m
  let key ← scheme.keygen seed (u32 b)
  match key with
  | none => ok "-"
  | some (pk, key) =>
    let signature ← scheme.sign key (u32 e) m
    match signature with
    | none => ok "-"
    | some signature => ok (print (bytes (pk.val ++ signature.val)))

/-! ## The specification -/

def specKeccakF (x : List UInt8) : String :=
  let state : KeccakState := Vector.ofFn fun i ↦ (fromLe ((x.drop (8 * i)).take 8)).toUInt64
  print ((Keccak.keccakF1600 state).toList.flatMap Keccak.wordBytes)

def specSign (seed : List UInt8) (b e : ℕ) (m : List UInt8) : String :=
  if h : b < Spec.H + 1 then
    let (pk, key) := run (Spec.keygen seed ⟨b, h⟩)
    match run (Spec.sign key e m) with
    | some signature => print (pk ++ signature)
    | none => "-"
  else "-"

/-! ## Lines -/

def both (line : List String) : String × String :=
  match line with
  | ["keccak_f", x] => (answer (modelKeccakF (parse x)), specKeccakF (parse x))
  | ["keccak256", x, y] =>
    (answer (modelKeccak256 (parse x) (parse y)), print (run (Spec.keccak256 (parse x ++ parse y))))
  | ["shake256", x, y] =>
    (answer (modelShake256 (parse x) (parse y)),
      print (run (Spec.shake256 (parse x ++ parse y) 300)))
  | ["verify", pk, m, signature] =>
    (answer (modelVerify (parse pk) (parse m) (parse signature)),
      toString (run (Spec.verify (parse pk) (parse m) (parse signature))))
  | ["sign", seed, b, e, m] =>
    let (seed, b, e, m) := (parse seed, b.toNat!, e.toNat!, parse m)
    (answer (modelSign seed b e m), specSign seed b e m)
  | _ => ("BAD INPUT", "BAD INPUT")

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let (model, spec) := both (line.trimAscii.toString.splitOn " ")
    IO.println s!"{model}\t{spec}"
    (← IO.getStdout).flush
