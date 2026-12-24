module

public import Batteries.Data.List.Basic
public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.Common
import all Batteries.Data.List.Basic

/-!
# `List.toChunks`, one chunk at a time

Batteries keeps the loop of `List.toChunks` private, so this file is a module that opens it. The
proof is the specification's (`Proof/Spec/Lists.lean`), which the specification's statements do not
import.
-/

public section

namespace libxmss.Proofs.Wots

/-- The chunking loop completes the chunk under way, then chunks the rest. -/
private theorem toChunks_go {α : Type} (n : ℕ) (hn : 0 < n) : ∀ (xs : List α) (acc₁ : Array α)
    (acc₂ : Array (List α)), acc₁.size ≤ n →
    List.toChunks.go n xs acc₁ acc₂ =
      acc₂.toList ++ (acc₁.toList ++ xs.take (n - acc₁.size)) ::
        List.toChunks n (xs.drop (n - acc₁.size))
  | [], acc₁, acc₂, _ => by simp [List.toChunks.go, List.toChunks]
  | x :: xs, acc₁, acc₂, h => by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [List.toChunks.go]
      split
      · next heq =>
        have heq' : acc₁.size = k + 1 := by simpa using heq
        rw [toChunks_go (k + 1) hn xs _ _ (by simp)]
        rw [heq', Nat.sub_self, List.take_zero, List.drop_zero, List.toChunks,
          toChunks_go (k + 1) hn xs #[x] #[] (by simp)]
        · simp
        · exact Nat.succ_ne_zero k
      · next hne =>
        have hne' : acc₁.size ≠ k + 1 := by simpa using hne
        rw [toChunks_go (k + 1) hn xs _ _ (by simp; omega)]
        obtain ⟨j, hj⟩ : ∃ j, k + 1 - acc₁.size = j + 1 := ⟨k - acc₁.size, by omega⟩
        have hj' : k + 1 - (acc₁.size + 1) = j := by omega
        simp [hj, hj']

/-- A nonempty list in chunks: its first `n` elements, then the chunks of the rest. -/
theorem toChunks_eq_cons {α : Type} (n : ℕ) (hn : 0 < n) (l : List α) (hl : l ≠ []) :
    l.toChunks n = l.take n :: (l.drop n).toChunks n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs =>
    rw [List.toChunks, toChunks_go (k + 1) hn xs #[x] #[] (by simp)]
    · simp
    · exact Nat.succ_ne_zero k

end libxmss.Proofs.Wots
