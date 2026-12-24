module

public import Batteries.Data.List.Basic
public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Common
import all Batteries.Data.List.Basic

/-! # A list in chunks

Batteries keeps the loop of `List.toChunks` private, so this file is a module that opens it. -/

public section

namespace libxmss.Proofs.Tree

/-- The chunking loop completes the chunk it is filling, then chunks the rest. -/
private theorem toChunks_go {α : Type} (n : ℕ) (hn : n ≠ 0) (xs : List α) (acc : Array α)
    (done : Array (List α)) (h : acc.size ≤ n) :
    List.toChunks.go n xs acc done =
      done.toList ++ (acc.toList ++ xs.take (n - acc.size)) ::
        List.toChunks n (xs.drop (n - acc.size)) := by
  induction xs generalizing acc done with
  | nil => simp [List.toChunks.go, List.toChunks]
  | cons x xs ih =>
    rw [List.toChunks.go]
    by_cases hs : acc.size = n
    · rw [ite_eq_left (by simpa using hs), ih _ _ (by simp; omega), hs, Nat.sub_self, List.take_zero,
        List.drop_zero, List.toChunks, ih _ _ (by simp; omega)]
      · simp
      · exact hn
    · rw [ite_eq_right (by simpa using hs), ih _ _ (by simp; omega)]
      obtain ⟨j, hj⟩ : ∃ j, n - acc.size = j + 1 := ⟨n - acc.size - 1, by omega⟩
      have hj' : n - (acc.size + 1) = j := by omega
      simp [hj, hj']

/-- The first chunk of a nonempty list is its first `n` elements. -/
theorem toChunks_cons {α : Type} (n : ℕ) (hn : n ≠ 0) (l : List α) (hl : l ≠ []) :
    l.toChunks n = l.take n :: (l.drop n).toChunks n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    rw [List.toChunks, toChunks_go (k + 1) hn xs #[x] #[] (by simp)]
    · simp
    · exact hn

/-- Chunk `i` of a list of `c * n` elements is the `n` elements from `i * n` on. -/
theorem toChunks_eq {α : Type} (n : ℕ) (hn : n ≠ 0) (c : ℕ) (l : List α) (hl : l.length = c * n) :
    l.toChunks n = (List.range c).map fun i ↦ (l.drop (i * n)).take n := by
  induction c generalizing l with
  | zero =>
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [List.toChunks]
  | succ c ih =>
    rw [Nat.succ_mul] at hl
    have hne : l ≠ [] := by rintro rfl; simp at hl; omega
    rw [toChunks_cons n hn l hne, ih (l.drop n) (by simp [hl]), List.range_succ_eq_map]
    simp [List.drop_drop, Nat.succ_mul, Nat.add_comm]

end libxmss.Proofs.Tree
