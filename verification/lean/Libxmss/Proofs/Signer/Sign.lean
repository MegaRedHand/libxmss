import Libxmss.Proofs.Signer.Signature

/-! # What the signer answers

`sign` and `sign_again_at_used_leaf` give the specification's signature. `Calls.lean` has the
theorems about many calls. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

/-- How `sign` and `sign_again_at_used_leaf` end: with the specification's signature. -/
theorem answer.spec (s : signer.Signer) (hs : SignerHolds s) (e : Std.U32)
    (he : e.val < 2 ^ s.key.b.val) (m : Array Std.U8 40#usize) :
    (do
      let (o, s1) ← signer.Signer.signature s e m
      match o with
      | none => ok (core.result.Result.Err signer.Refused.NoRandomizer, s1)
      | some x => ok (core.result.Result.Ok x, s1)) ⦃ (r, s') =>
        SignerHolds s' ∧ s'.key = s.key ∧ s'.next = s.next ∧
        match run (Spec.sign (secretKey s.key) e.val (bytes m.val)) with
        | none => r = .Err .NoRandomizer
        | some x => ∃ y, r = .Ok y ∧ bytes y.val = x ⦄ := by
  refine WP.spec_bind (Signer.signature.spec s hs e he m) fun (o, s1) ⟨h1, h2, h3, h4⟩ ↦ ?_
  rw [← h4]
  cases o with
  | none => exact (WP.spec_ok _).2 ⟨h1, h2, h3, rfl⟩
  | some x => exact (WP.spec_ok _).2 ⟨h1, h2, h3, x, rfl, rfl⟩

/-- What `Signer::sign` answers, by the specification and the leaf indices used before. -/
theorem Signer.sign.spec (s : signer.Signer) (hs : SignerHolds s) (e : Std.U32)
    (m : Array Std.U8 40#usize) :
    signer.Signer.sign s e m ⦃ (r, s') =>
      SignerHolds s' ∧ s'.key = s.key ∧
      if 2 ^ s.key.b.val ≤ e.val then r = .Err .OutOfRange ∧ s' = s
      else if e.val < s.next.val then r = .Err .Used ∧ s' = s
      else s'.next.val = e.val + 1 ∧
        match run (Spec.sign (secretKey s.key) e.val (bytes m.val)) with
        | none => r = .Err .NoRandomizer
        | some x => ∃ y, r = .Ok y ∧ bytes y.val = x ⦄ := by
  rw [signer.Signer.sign]
  simp only [lift, bind_ok]
  refine WP.spec_bind (size.spec s.key.b hs.key.b_le) fun i hi ↦ ?_
  have hcast : (UScalar.cast .U64 e).val = e.val := by simp
  have h32 : e.val < 2 ^ 32 := by scalar_tac
  by_cases h : 2 ^ s.key.b.val ≤ e.val
  · rw [ite_eq_left (show UScalar.cast .U64 e ≥ i by scalar_tac)]
    exact (WP.spec_ok _).2 ⟨hs, rfl, Eq.mpr (ite_eq_left h) ⟨rfl, rfl⟩⟩
  rw [ite_eq_right (show ¬ UScalar.cast .U64 e ≥ i by scalar_tac)]
  by_cases hu : e.val < s.next.val
  · rw [ite_eq_left (show UScalar.cast .U64 e < s.next by scalar_tac)]
    exact (WP.spec_ok _).2 ⟨hs, rfl,
      Eq.mpr (ite_eq_right h) (Eq.mpr (ite_eq_left hu) ⟨rfl, rfl⟩)⟩
  rw [ite_eq_right (show ¬ UScalar.cast .U64 e < s.next by scalar_tac)]
  refine WP.spec_bind (U64.add_spec (by scalar_tac)) fun n hn ↦ ?_
  have hn : n.val = e.val + 1 := by rw [hn, hcast]; rfl
  refine WP.spec_mono (answer.spec { s with next := n } ⟨hs.key, hs.cache, hs.threads, hs.engine⟩
    e (Nat.lt_of_not_le h) m) fun (r, s') ⟨h1, h2, h3, h4⟩ ↦ ?_
  exact ⟨h1, h2, Eq.mpr (ite_eq_right h) (Eq.mpr (ite_eq_right hu) ⟨by rw [h3]; exact hn, h4⟩)⟩

/-- What `sign_again_at_used_leaf` answers: the same, at the leaf indices used before too. -/
theorem Signer.sign_again.spec (s : signer.Signer) (hs : SignerHolds s) (e : Std.U32)
    (m : Array Std.U8 40#usize) :
    signer.Signer.sign_again_at_used_leaf s e m ⦃ (r, s') =>
      SignerHolds s' ∧ s'.key = s.key ∧
      if 2 ^ s.key.b.val ≤ e.val then r = .Err .OutOfRange ∧ s' = s
      else s'.next.val = max s.next.val (e.val + 1) ∧
        match run (Spec.sign (secretKey s.key) e.val (bytes m.val)) with
        | none => r = .Err .NoRandomizer
        | some x => ∃ y, r = .Ok y ∧ bytes y.val = x ⦄ := by
  rw [signer.Signer.sign_again_at_used_leaf]
  simp only [lift, bind_ok]
  refine WP.spec_bind (size.spec s.key.b hs.key.b_le) fun i hi ↦ ?_
  have hcast : (UScalar.cast .U64 e).val = e.val := by simp
  have h32 : e.val < 2 ^ 32 := by scalar_tac
  by_cases h : 2 ^ s.key.b.val ≤ e.val
  · rw [ite_eq_left (show UScalar.cast .U64 e ≥ i by scalar_tac)]
    exact (WP.spec_ok _).2 ⟨hs, rfl, Eq.mpr (ite_eq_left h) ⟨rfl, rfl⟩⟩
  rw [ite_eq_right (show ¬ UScalar.cast .U64 e ≥ i by scalar_tac)]
  refine WP.spec_bind (Pₘ := fun n : Std.U64 ↦ n.val = max s.next.val (e.val + 1)) ?_ fun n hn ↦ ?_
  · by_cases hu : UScalar.cast .U64 e ≥ s.next
    · rw [ite_eq_left hu]
      refine WP.spec_mono (U64.add_spec (by scalar_tac)) fun n hn ↦ ?_
      have hu : s.next.val ≤ e.val := by scalar_tac
      rw [hn, hcast, Nat.max_eq_right (by omega)]; rfl
    · rw [ite_eq_right hu, WP.spec_ok]
      have hu : e.val < s.next.val := by scalar_tac
      omega
  refine WP.spec_mono (answer.spec { s with next := n } ⟨hs.key, hs.cache, hs.threads, hs.engine⟩
    e (Nat.lt_of_not_le h) m) fun (r, s') ⟨h1, h2, h3, h4⟩ ↦ ?_
  exact ⟨h1, h2, Eq.mpr (ite_eq_right h) ⟨by rw [h3]; exact hn, h4⟩⟩

/-- Two signers of the same key give the same signature of a message at a leaf index, whatever each
signed before. -/
theorem Signer.sign_again.deterministic (s t : signer.Signer) (hs : SignerHolds s)
    (ht : SignerHolds t) (h : secretKey s.key = secretKey t.key) (e : Std.U32)
    (m : Array Std.U8 40#usize) :
    ∃ r s' t', signer.Signer.sign_again_at_used_leaf s e m = ok (r, s') ∧
      signer.Signer.sign_again_at_used_leaf t e m = ok (r, t') := by
  obtain ⟨⟨r, s'⟩, h1, -, -, h2⟩ := exists_ok (Signer.sign_again.spec s hs e m)
  obtain ⟨⟨r', t'⟩, h3, -, -, h4⟩ := exists_ok (Signer.sign_again.spec t ht e m)
  have hb : s.key.b.val = t.key.b.val := congrArg Spec.SecretKey.b h
  refine ⟨r, s', t', h1, ?_⟩
  rw [h3]
  congr 2
  rw [← hb, ← h] at h4
  split_ifs at h2 h4 with ho
  · rw [h2.1, h4.1]
  · replace h2 := h2.2
    replace h4 := h4.2
    cases hx : run (Spec.sign (secretKey s.key) e.val (bytes m.val)) with
    | none => rw [hx] at h2 h4; exact h4.trans h2.symm
    | some x =>
      rw [hx] at h2 h4
      obtain ⟨y, rfl, hy⟩ := h2
      obtain ⟨z, rfl, hz⟩ := h4
      rw [(Array.eq_iff _ _).2 (bytes_injective (hz.trans hy.symm))]

end libxmss.Proofs
