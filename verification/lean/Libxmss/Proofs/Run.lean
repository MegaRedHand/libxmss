import Libxmss.Code.Funs
import Scheme.Spec

/-! # The specification as a function

The specification computes over oracles for the permutation. `run` answers them with the
specification's own Keccak-f[1600]. The scheme draws no coin and never calls the inverse. -/

open Aeneas Aeneas.Std
open leanXMSS leanXMSS.Spec leanXMSS.Model OracleComp OracleSpec

namespace libxmss.Proofs

/-- The oracles, answered by the specification's Keccak-f[1600]. -/
def keccakOracle : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

/-- What a computation of the specification returns over Keccak-f[1600]. -/
def run {α : Type} (x : Perm α) : α := Id.run (simulateQ keccakOracle x)

@[simp] theorem run_pure {α : Type} (a : α) : run (pure a) = a := by simp [run]

@[simp] theorem run_bind {α β : Type} (x : Perm α) (f : α → Perm β) :
    run (x >>= f) = run (f (run x)) := by simp [run]

@[simp] theorem run_map {α β : Type} (f : α → β) (x : Perm α) : run (f <$> x) = f (run x) := by
  simp [run]

/-- The permutation's oracle is Keccak-f[1600]. -/
@[simp] theorem run_query (s : KeccakState) : run (queryPermutation s) = Keccak.keccakF1600 s := by
  simp [run, queryPermutation, keccakOracle]
  rfl

/-- A `mapM` runs item by item. -/
@[simp] theorem run_mapM {α β : Type} (f : α → Perm β) (l : List α) :
    run (l.mapM f) = l.map fun a ↦ run (f a) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.mapM_cons, ih]

/-- A Rust byte as the specification's. -/
def byte (x : Std.U8) : UInt8 := ⟨x.bv⟩

/-- Rust bytes as the specification's byte string. -/
def bytes (x : List Std.U8) : Bytes := x.map byte

@[simp] theorem bytes_length (x : List Std.U8) : (bytes x).length = x.length := by simp [bytes]

@[simp] theorem bytes_append (x y : List Std.U8) : bytes (x ++ y) = bytes x ++ bytes y := by
  simp [bytes]

theorem bytes_injective : Function.Injective bytes := by
  refine List.map_injective_iff.2 fun x y h ↦ ?_
  cases x; cases y; simp_all [byte]

end libxmss.Proofs
