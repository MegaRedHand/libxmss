import Libxmss.Proofs.Lanes.Hash.Lanes

/-! # The block that the chain secrets come from -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Keccak libxmss.Proofs.Hash

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-! ### The seed's words -/

theorem word_at.spec (x : Slice Std.U8) (at_ : Std.Usize) (c : ℕ) (hc : at_.val = 8 * c)
    (h : at_.val + 8 ≤ x.val.length) :
    lanes.word_at x at_ ⦃ r => word r = littleEndianLane (bytes x.val) c ⦄ := by
  unfold lanes.word_at
  refine WP.spec_bind (Slice.index_usize_spec x at_ (by scalar_tac)) fun x0 h0 ↦ ?_
  refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
  replace hi1 : i1.val = at_.val + 1 := hi1
  refine WP.spec_bind (Slice.index_usize_spec x i1 (by scalar_tac)) fun x1 h1 ↦ ?_
  refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i2 hi2 ↦ ?_
  replace hi2 : i2.val = at_.val + 2 := hi2
  refine WP.spec_bind (Slice.index_usize_spec x i2 (by scalar_tac)) fun x2 h2 ↦ ?_
  refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i3 hi3 ↦ ?_
  replace hi3 : i3.val = at_.val + 3 := hi3
  refine WP.spec_bind (Slice.index_usize_spec x i3 (by scalar_tac)) fun x3 h3 ↦ ?_
  refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i4 hi4 ↦ ?_
  replace hi4 : i4.val = at_.val + 4 := hi4
  refine WP.spec_bind (Slice.index_usize_spec x i4 (by scalar_tac)) fun x4 h4 ↦ ?_
  refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i5 hi5 ↦ ?_
  replace hi5 : i5.val = at_.val + 5 := hi5
  refine WP.spec_bind (Slice.index_usize_spec x i5 (by scalar_tac)) fun x5 h5 ↦ ?_
  refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i6 hi6 ↦ ?_
  replace hi6 : i6.val = at_.val + 6 := hi6
  refine WP.spec_bind (Slice.index_usize_spec x i6 (by scalar_tac)) fun x6 h6 ↦ ?_
  refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i7 hi7 ↦ ?_
  replace hi7 : i7.val = at_.val + 7 := hi7
  refine WP.spec_bind (Slice.index_usize_spec x i7 (by scalar_tac)) fun x7 h7 ↦ ?_
  rw [WP.spec_ok, u64_from_le_bytes]
  have g : ∀ (j : ℕ) (hj : j < x.val.length), (bytes x.val).getD j 0 = byte x.val[j] :=
      fun j hj ↦ by
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp [bytes]
  refine lane_congr fun t ht ↦ ?_
  rw [g _ (by omega)]
  simp only [← hc]
  interval_cases t
  · exact congrArg byte (h0.trans (by simp only [Nat.add_zero]))
  · exact congrArg byte (h1.trans (by simp only [hi1]))
  · exact congrArg byte (h2.trans (by simp only [hi2]))
  · exact congrArg byte (h3.trans (by simp only [hi3]))
  · exact congrArg byte (h4.trans (by simp only [hi4]))
  · exact congrArg byte (h5.trans (by simp only [hi5]))
  · exact congrArg byte (h6.trans (by simp only [hi6]))
  · exact congrArg byte (h7.trans (by simp only [hi7]))

theorem seed_words.spec (seed : Array Std.U8 32#usize) :
    lanes.seed_words seed ⦃ w =>
      ∀ c < 4, word w.val[c]! = littleEndianLane (bytes seed.val) c ⦄ := by
  unfold lanes.seed_words
  have hl : seed.to_slice.val.length = 32 := by rw [to_slice_val]; simp
  simp only [lift, bind_ok]
  refine WP.spec_bind (word_at.spec _ 0#usize 0 rfl (by rw [hl]; decide)) fun w0 h0 ↦ ?_
  refine WP.spec_bind (word_at.spec _ 8#usize 1 rfl (by rw [hl]; decide)) fun w1 h1 ↦ ?_
  refine WP.spec_bind (word_at.spec _ 16#usize 2 rfl (by rw [hl]; decide)) fun w2 h2 ↦ ?_
  refine WP.spec_bind (word_at.spec _ 24#usize 3 rfl (by rw [hl]; decide)) fun w3 h3 ↦ ?_
  rw [WP.spec_ok]
  rw [to_slice_val] at h0 h1 h2 h3
  intro c hc
  interval_cases c
  exacts [h0, h1, h2, h3]

/-! ### The block -/

/-- The state of the secrets, entry by entry. -/
private theorem secrets_entries {α : Type} (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 l : α) :
    ((((((((((((Array.repeat 25#usize z).set 0#usize a0).set 1#usize a1).set 2#usize a2).set
      3#usize a3).set 4#usize a4).set 5#usize a5).set 6#usize a6).set 7#usize a7).set 8#usize
      a8).set 9#usize a9).set 16#usize l).val =
      [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, z, z, z, z, z, z, l, z, z, z, z, z, z, z, z] := by
  simp only [Array.set_val_eq, Array.repeat_val, UScalar.ofNatCore_val_eq]
  rfl

private theorem word_or (x y : Std.U64) : word (x ||| y) = word x ||| word y := rfl

private theorem pad_word : (31#u64 <<< 16#i32 : Result Std.U64) ⦃ c =>
    word c = pack 0 0 0x1f 0 0 0 0 0 ⦄ := by
  refine WP.spec_mono (word_shl _ _ 16 (by simp) (by decide)) fun c hc ↦ ?_
  rw [hc]
  decide

/-- The lanes of 32 bytes. -/
private theorem seed_lanes (s : Bytes) (h : s.length = 32) :
    ∃ s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25
      s26 s27 s28 s29 s30 s31,
      s = [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18,
        s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31] ∧
      littleEndianLane s 0 = pack s0 s1 s2 s3 s4 s5 s6 s7 ∧
      littleEndianLane s 1 = pack s8 s9 s10 s11 s12 s13 s14 s15 ∧
      littleEndianLane s 2 = pack s16 s17 s18 s19 s20 s21 s22 s23 ∧
      littleEndianLane s 3 = pack s24 s25 s26 s27 s28 s29 s30 s31 := by
  match s, h with
  | [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20,
    s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31], _ =>
    exact ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18,
      s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, rfl, rfl, rfl, rfl, rfl⟩

private theorem field_zero : field 0 = pack 0 0 0 0 0 0 0 0 := rfl

attribute [local irreducible] pack

/-- The words of the secrets' message. -/
private theorem secrets_words
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 e0 e1 e2 e3 s0 s1 s2 s3
      s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28
      s29 s30 s31 : UInt8) :
    let Z := pack 0 0 0 0 0 0 0 0
    blockWords 0x1f
        [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 5, e0, e1, e2, e3, 0, 0, 0, 0, 0, 0, 0, 0, s0, s1, s2, s3, s4,
          s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23,
          s24, s25, s26, s27, s28, s29, s30, s31] =
      [pack a0 a1 a2 a3 a4 a5 a6 a7, pack a8 a9 a10 a11 a12 a13 a14 a15,
        pack a16 a17 a18 a19 0 0 0 0, pack 0 0 0 0 0 5 e0 e1, pack e2 e3 0 0 0 0 0 0,
        pack 0 0 s0 s1 s2 s3 s4 s5, pack s6 s7 s8 s9 s10 s11 s12 s13,
        pack s14 s15 s16 s17 s18 s19 s20 s21, pack s22 s23 s24 s25 s26 s27 s28 s29,
        pack s30 s31 0x1f 0 0 0 0 0, Z, Z, Z, Z, Z, Z, pack 0 0 0 0 0 0 0 0x80, Z, Z, Z, Z, Z, Z,
        Z, Z] := by
  rw [blockWords_eq _ _ (by simp)]
  rfl

/-- `secrets` starts from a state that holds the secrets' message. -/
theorem secrets_block (p : Array Std.U64 3#usize) (P : Bytes) (hp : Holds p P) (s : Bytes)
    (hs : s.length = 32) (seed : Array Std.U64 4#usize)
    (hseed : ∀ c < 4, word seed.val[c]! = littleEndianLane s c) (e : S)
    (Q : Array S 204#usize → Prop)
    (hQ : ∀ (a : Array S 25#usize) (out : Array S 204#usize), (∀ k < K.width, ∀ e' : ℕ,
      K.lane e k = field e' →
      a.val.map (K.lane · k) = blockWords 0x1f (P ++ Spec.adrs Spec.WOTS_PRF e' ++ s)) →
      lanes.secrets_loop L a out 0#usize ⦃ Q ⦄) :
    lanes.secrets L p seed e ⦃ Q ⦄ := by
  unfold lanes.secrets
  refine WP.spec_bind (K.splat _) fun zero hzero ↦ ?_
  refine WP.spec_bind (lanes_splat.spec K p P hp) fun p' hp' ↦ ?_
  refine WP.spec_bind (prefix.spec K _ _ _ _ _) fun head hhead ↦ ?_
  simp (disch := simp) only [lift, bind_ok, index_eq, update_eq, LAST_eq]
  refine WP.spec_bind (word_shl _ _ 16 (by simp) (by decide)) fun c1 hc1 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t5 h5 ↦ ?_
  refine WP.spec_bind (word_shr _ _ 48 (by simp) (by decide)) fun c2 hc2 ↦ ?_
  refine WP.spec_bind (word_shl _ _ 16 (by simp) (by decide)) fun c4 hc4 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t6 h6 ↦ ?_
  refine WP.spec_bind (word_shr _ _ 48 (by simp) (by decide)) fun c6 hc6 ↦ ?_
  refine WP.spec_bind (word_shl _ _ 16 (by simp) (by decide)) fun c8 hc8 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t7 h7 ↦ ?_
  refine WP.spec_bind (word_shr _ _ 48 (by simp) (by decide)) fun c10 hc10 ↦ ?_
  refine WP.spec_bind (word_shl _ _ 16 (by simp) (by decide)) fun c12 hc12 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t8 h8 ↦ ?_
  refine WP.spec_bind (word_shr _ _ 48 (by simp) (by decide)) fun c14 hc14 ↦ ?_
  refine WP.spec_bind pad_word fun c15 hc15 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t9 h9 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t10 h10 ↦ ?_
  refine hQ _ _ fun k hk e' he ↦ ?_
  rw [secrets_entries]
  obtain ⟨u0, u1, u2, u3, u4, -⟩ := hhead k hk
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
    a18, a19, rfl, l0, l1, l2⟩ := value_bytes (hp' k hk)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, rfl, m0, m1, m2, m3⟩ := seed_lanes
    s hs
  obtain ⟨e0, e1, e2, e3, he', fe⟩ := field_eq e'
  have s0' := hseed 0 (by decide)
  have s1' := hseed 1 (by decide)
  have s2' := hseed 2 (by decide)
  have s3' := hseed 3 (by decide)
  have hz := (hzero k hk).trans word_zero
  have hl := (h10 k hk).trans word_last
  have hkind : byte hash.WOTS_PRF = 5 := by rw [hash.WOTS_PRF]; rfl
  simp only [List.map_cons, List.map_nil, UScalar.ofNatCore_val_eq, u0, u1, u2, u3, u4, l0, l1, l2,
    hz, hl, h5 k hk, h6 k hk, h7 k hk, h8 k hk, h9 k hk, word_or, hc1, hc2, hc4, hc6, hc8, hc10,
    hc12, hc14, hc15, s0', s1', s2', s3', m0, m1, m2, m3, he, fe, field_zero, hkind, pack_xor,
    pack_or, pack_shl16, pack_shr16, pack_shl48, pack_shr48, UInt8.xor_zero, UInt8.zero_xor,
    UInt8.or_zero, UInt8.zero_or]
  rw [Spec.adrs, he']
  exact (secrets_words ..).symm

end libxmss.Proofs
