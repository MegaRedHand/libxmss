import Libxmss.Proofs.Lanes.Hash.Blocks

/-! # The block of a chain step -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Keccak libxmss.Proofs.Hash

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- The state of a chain step, entry by entry. -/
private theorem chain_entries {α : Type} (z a0 a1 a2 a3 a4 a5 a6 a7 l : α) :
    ((((((((((Array.repeat 25#usize z).set 0#usize a0).set 1#usize a1).set 2#usize a2).set 3#usize
      a3).set 4#usize a4).set 5#usize a5).set 6#usize a6).set 7#usize a7).set 16#usize l).val =
    [a0, a1, a2, a3, a4, a5, a6, a7, z, z, z, z, z, z, z, z, l, z, z, z, z, z, z, z, z] := by
  simp only [Array.set_val_eq, Array.repeat_val, UScalar.ofNatCore_val_eq]
  rfl

private theorem CHAIN_word : UScalar.cast .U64 hash.CHAIN <<< 40#i32 ⦃ c =>
    word c = pack 0 0 0 0 0 0 0 0 ⦄ := by
  refine WP.spec_mono (word_shl _ _ 40 (by simp) (by decide)) fun c hc ↦ ?_
  rw [hc, hash.CHAIN]
  decide

attribute [local irreducible] pack

/-- The words of a chain step's message. -/
private theorem chain_words
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 e0 e1 e2 e3 i0 i1 i2 i3
      j0 j1 j2 j3 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 : UInt8) :
    let Z := pack 0 0 0 0 0 0 0 0
    blockWords 1
        [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, e0, e1, e2, e3, i0, i1, i2, i3, j0, j1, j2, j3, b0, b1, b2,
          b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19] =
      [pack a0 a1 a2 a3 a4 a5 a6 a7, pack a8 a9 a10 a11 a12 a13 a14 a15,
        pack a16 a17 a18 a19 0 0 0 0, pack 0 0 0 0 0 0 e0 e1, pack e2 e3 i0 i1 i2 i3 j0 j1,
        pack j2 j3 b0 b1 b2 b3 b4 b5, pack b6 b7 b8 b9 b10 b11 b12 b13,
        pack b14 b15 b16 b17 b18 b19 1 0, Z, Z, Z, Z, Z, Z, Z, Z, pack 0 0 0 0 0 0 0 0x80, Z, Z, Z,
        Z, Z, Z, Z, Z] := by
  rw [blockWords_eq _ _ (by simp)]
  rfl

/-- `chain_step` hashes a state that holds the message of a chain step. -/
theorem chain_step_block (p v : Array S 3#usize) (e i j : S) (Q : Array S 3#usize → Prop)
    (hQ : ∀ a : Array S 25#usize, (∀ k < K.width, ∀ (P x : Bytes) (e' i' j' : ℕ),
      K.Holds p k P → K.Holds v k x →
      K.lane e k = field e' → K.lane i k = field i' → K.lane j k = field j' →
      a.val.map (K.lane · k) = blockWords 0x01 (P ++ Spec.adrs Spec.CHAIN e' i' j' ++ x)) →
      lanes.hash L a ⦃ Q ⦄) :
    lanes.chain_step L p e i j v ⦃ Q ⦄ := by
  unfold lanes.chain_step
  simp (disch := simp) only [lift, bind_ok, index_eq, update_eq, LAST_eq]
  refine WP.spec_bind (K.splat _) fun zero hzero ↦ ?_
  refine WP.spec_bind CHAIN_word fun c hc ↦ ?_
  refine WP.spec_bind (K.splat _) fun t3 h3 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t4 h4 ↦ ?_
  refine WP.spec_bind (K.xor _ _) fun t5 h5 ↦ ?_
  refine WP.spec_bind (K.shr _ _ (by simp)) fun t6 h6 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t7 h7 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t8 h8 ↦ ?_
  refine WP.spec_bind (K.xor3 _ _ _) fun t9 h9 ↦ ?_
  refine WP.spec_bind (K.shr _ _ (by simp)) fun t10 h10 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t12 h12 ↦ ?_
  refine WP.spec_bind (K.xor _ _) fun t13 h13 ↦ ?_
  refine WP.spec_bind (K.shr _ _ (by simp)) fun t14 h14 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t16 h16 ↦ ?_
  refine WP.spec_bind (K.xor _ _) fun t17 h17 ↦ ?_
  refine WP.spec_bind (K.shr _ _ (by simp)) fun t18 h18 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t20 h20 ↦ ?_
  refine WP.spec_bind (one_shl _ 6 (by simp) (by decide)) fun c' hc' ↦ ?_
  refine WP.spec_bind (K.splat _) fun t21 h21 ↦ ?_
  refine WP.spec_bind (K.xor3 _ _ _) fun t22 h22 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t23 h23 ↦ ?_
  refine hQ _ fun k hk P x e' i' j' hP hx he hi hj ↦ ?_
  rw [chain_entries]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    rfl, l0, l1, l2⟩ := value_bytes hP
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    rfl, m0, m1, m2⟩ := value_bytes hx
  obtain ⟨e0, e1, e2, e3, he', fe⟩ := field_eq e'
  obtain ⟨i0, i1, i2, i3, hi', fi⟩ := field_eq i'
  obtain ⟨j0, j1, j2, j3, hj', fj⟩ := field_eq j'
  have hz := (hzero k hk).trans word_zero
  have hl := (h23 k hk).trans word_last
  change word c' = pack 0 0 0 0 0 0 1 0 at hc'
  simp only [List.map_cons, List.map_nil, l0, l1, l2, hz, hl, h5 k hk, h9 k hk, h13 k hk, h17 k hk,
    h22 k hk, h3 k hk, h4 k hk, h6 k hk, h7 k hk, h8 k hk, h10 k hk, h12 k hk, h14 k hk, h16 k hk,
    h18 k hk, h20 k hk, h21 k hk, m0, m1, m2, he, hi, hj, fe, fi, fj,
    UScalar.ofNatCore_val_eq, hc, hc', pack_xor, pack_shl16, pack_shr16, pack_shl48, pack_shr48,
    UInt8.xor_zero, UInt8.zero_xor]
  rw [Spec.adrs, he', hi', hj']
  exact (chain_words ..).symm

end libxmss.Proofs
