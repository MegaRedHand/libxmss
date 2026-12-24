import Libxmss.Proofs.Lanes.Hash.Blocks

/-! # The block of a node -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Keccak libxmss.Proofs.Hash

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- The state of a node, entry by entry. -/
private theorem node_entries {α : Type} (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 l : α) :
    (((((((((((((Array.repeat 25#usize z).set 0#usize a0).set 1#usize a1).set 2#usize a2).set
      3#usize a3).set 4#usize a4).set 5#usize a5).set 6#usize a6).set 7#usize a7).set 8#usize
      a8).set 9#usize a9).set 10#usize a10).set 16#usize l).val =
      [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, z, z, z, z, z, l, z, z, z, z, z, z, z, z] := by
  simp only [Array.set_val_eq, Array.repeat_val, UScalar.ofNatCore_val_eq]
  rfl

attribute [local irreducible] pack

/-- The words of a node's message. -/
private theorem node_words
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 i0 i1 i2 i3 j0 j1 j2 j3
      b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 c0 c1 c2 c3 c4 c5 c6 c7
      c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 : UInt8) :
    let Z := pack 0 0 0 0 0 0 0 0
    blockWords 1
        [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, i0, i1, i2, i3, j0, j1, j2, j3, b0, b1, b2, b3,
          b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, c0, c1, c2, c3,
          c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19] =
      [pack a0 a1 a2 a3 a4 a5 a6 a7, pack a8 a9 a10 a11 a12 a13 a14 a15,
        pack a16 a17 a18 a19 0 0 0 0, pack 0 0 0 0 0 2 0 0, pack 0 0 i0 i1 i2 i3 j0 j1,
        pack j2 j3 b0 b1 b2 b3 b4 b5, pack b6 b7 b8 b9 b10 b11 b12 b13,
        pack b14 b15 b16 b17 b18 b19 c0 c1, pack c2 c3 c4 c5 c6 c7 c8 c9,
        pack c10 c11 c12 c13 c14 c15 c16 c17, pack c18 c19 1 0 0 0 0 0, Z, Z, Z, Z, Z,
        pack 0 0 0 0 0 0 0 0x80, Z, Z, Z, Z, Z, Z, Z, Z] := by
  rw [blockWords_eq _ _ (by simp)]
  rfl

/-- `nodes` hashes a state that holds the message of a node. -/
theorem nodes_block (p left right : Array S 3#usize) (z : Std.U32) (j : S)
    (Q : Array S 3#usize → Prop)
    (hQ : ∀ a : Array S 25#usize, (∀ k < K.width, ∀ (P x y : Bytes) (j' : ℕ),
      K.Holds p k P → K.Holds left k x → K.Holds right k y → K.lane j k = field j' →
      a.val.map (K.lane · k) = blockWords 0x01 (P ++ Spec.adrs Spec.TREE 0 z.val j' ++ (x ++ y))) →
      lanes.hash L a ⦃ Q ⦄) :
    lanes.nodes L p z j left right ⦃ Q ⦄ := by
  unfold lanes.nodes
  refine WP.spec_bind (K.splat _) fun zero hzero ↦ ?_
  refine WP.spec_bind (prefix.spec K _ _ _ _ _) fun head hhead ↦ ?_
  simp (disch := simp) only [bind_ok, index_eq, update_eq, LAST_eq]
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t7 h7 ↦ ?_
  refine WP.spec_bind (K.xor _ _) fun t8 h8 ↦ ?_
  refine WP.spec_bind (K.shr _ _ (by simp)) fun t9 h9 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t11 h11 ↦ ?_
  refine WP.spec_bind (K.xor _ _) fun t12 h12 ↦ ?_
  refine WP.spec_bind (K.shr _ _ (by simp)) fun t13 h13 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t15 h15 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t17 h17 ↦ ?_
  refine WP.spec_bind (K.xor3 _ _ _) fun t18 h18 ↦ ?_
  refine WP.spec_bind (K.shr _ _ (by simp)) fun t19 h19 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t21 h21 ↦ ?_
  refine WP.spec_bind (K.xor _ _) fun t22 h22 ↦ ?_
  refine WP.spec_bind (K.shr _ _ (by simp)) fun t23 h23 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t25 h25 ↦ ?_
  refine WP.spec_bind (K.xor _ _) fun t26 h26 ↦ ?_
  refine WP.spec_bind (K.shr _ _ (by simp)) fun t27 h27 ↦ ?_
  refine WP.spec_bind (one_shl _ 2 (by simp) (by decide)) fun c hc ↦ ?_
  refine WP.spec_bind (K.splat _) fun t28 h28 ↦ ?_
  refine WP.spec_bind (K.xor _ _) fun t29 h29 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t30 h30 ↦ ?_
  refine hQ _ fun k hk P x y j' hP hx hy hj ↦ ?_
  rw [node_entries]
  obtain ⟨u0, u1, u2, u3, u4, u5⟩ := hhead k hk
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, rfl, l0, l1, l2⟩ := value_bytes hP
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17,
    b18, b19, rfl, m0, m1, m2⟩ := value_bytes hx
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
    c18, c19, rfl, n0, n1, n2⟩ := value_bytes hy
  obtain ⟨i0, i1, i2, i3, hi', fi⟩ := field_eq z.val
  obtain ⟨j0, j1, j2, j3, hj', fj⟩ := field_eq j'
  have hz := (hzero k hk).trans word_zero
  have hl := (h30 k hk).trans word_last
  have hkind : byte hash.TREE = 2 := by rw [hash.TREE]; rfl
  change word c = pack 0 0 1 0 0 0 0 0 at hc
  simp only [List.map_cons, List.map_nil, UScalar.ofNatCore_val_eq, u0, u1, u2, u3, u4, u5, l0, l1,
    l2, m0, m1, m2, n0, n1, n2, hz, hl, h8 k hk, h12 k hk, h18 k hk, h22 k hk, h26 k hk, h29 k hk,
    h7 k hk, h9 k hk, h11 k hk, h13 k hk, h15 k hk, h17 k hk, h19 k hk, h21 k hk, h23 k hk, h25 k
    hk, h27 k hk, h28 k hk, hj, fi, fj, hc, hkind, pack_xor, pack_shl16, pack_shr16, pack_shl48,
    pack_shr48, UInt8.xor_zero, UInt8.zero_xor]
  rw [Spec.adrs, hi', hj']
  exact (node_words ..).symm

end libxmss.Proofs
