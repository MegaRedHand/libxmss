import Libxmss.Proofs.Signer.Sign

/-! # The signers that key generation makes

They satisfy `SignerHolds`, so the theorems about signers say something about real ones. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

/-- The signer of a finished key generation, on one thread and with an empty cache, holds. -/
theorem Keygen.finish.holds (seed : Array Std.U8 32#usize) (b : Std.U32) (g : signer.Keygen)
    (hg : KeygenHolds g seed b) (next : Std.U64) (pk : Array Std.U8 40#usize) (s : signer.Signer)
    (h : signer.Keygen.finish g next = ok (some (pk, s))) :
    SignerHolds s ∧ s.next = next ∧ ∃ h : b.val < Spec.H + 1,
      (bytes pk.val, secretKey s.key) = run (Spec.keygen (bytes seed.val) ⟨b.val, h⟩) := by
  have hf := Keygen.finish.spec seed b g hg next
  rw [h, WP.spec_ok] at hf
  split_ifs at hf
  obtain ⟨_, _, heq, hk, hn, hfirst, ht, he, hrun⟩ := hf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
  exact ⟨⟨hk, fun first h ↦ (by rw [hfirst] at h; cases h), .inl ht.le, he⟩, hn, hrun⟩

/-- From every seed and `b ≤ 32`, one step of key generation on one thread makes a signer. Nothing
is assumed about threads. -/
theorem Keygen.makes_signer (seed : Array Std.U8 32#usize) (b : Std.U32) (hb : b.val ≤ 32)
    (next : Std.U64) :
    ∃ g g' pk s, signer.Keygen.new seed b (alloc.vec.Vec.new _) = ok (some g) ∧
      signer.Keygen.advance g 4194304#usize 1#usize = ok g' ∧
      signer.Keygen.finish g' next = ok (some (pk, s)) ∧ KeygenHolds g' seed b ∧ SignerHolds s := by
  obtain ⟨g, ho, hg⟩ := Keygen.start.spec seed b hb
  obtain ⟨g', hg1, hg', hl⟩ := exists_ok (Keygen.advance.spec seed b g hg 4194304#usize 1#usize
    (.inl (by simp)))
  have hN : 2 ^ (b.val - min 10 b.val) ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) (by omega)
  have hl : g'.nodes.val.length = 2 ^ (b.val - min 10 b.val) := by
    rw [hl, show (4194304#usize : Std.Usize).val = 2 ^ 22 by simp]
    exact Nat.min_eq_right (hN.trans (Nat.le_add_left _ _))
  obtain ⟨o, ho', h⟩ := exists_ok (Keygen.finish.spec seed b g' hg' next)
  rw [ite_eq_left hl] at h
  obtain ⟨pk, s, rfl, -⟩ := h
  exact ⟨g, g', pk, s, ho, hg1, ho', hg', (Keygen.finish.holds seed b g' hg' next pk s ho').1⟩

end libxmss.Proofs
