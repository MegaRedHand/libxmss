import Libxmss.Proofs.Lanes.Arrays
import Libxmss.Proofs.Vrf.Words

/-! # leanVRF: the stream that the secrets of a batch come from -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Model leanXMSS.Keccak libxmss.Proofs.Hash

namespace libxmss.Proofs.Vrf

/-- What SHAKE256 hashes to give the secrets of a batch. -/
def secretMessage (seed : Bytes) (batch : ℕ) : Bytes :=
  LeanVrf.secretDomain ++ seed ++ LeanVrf.littleEndian 8 batch

/-- A word of a batch's stream is a lane of the state, permuted once for each block before it. -/
theorem secretBatch_lane (seed : Bytes) (batch q : ℕ) (h : q < 5120) :
    littleEndianLane (LeanVrf.secretBatch seed batch) q =
      lane (keccakF1600^[q / 17] (absorbed 0x1f (secretMessage seed batch))) (q % 17) := by
  rw [LeanVrf.secretBatch, shake256_eq, run_shake256]
  exact (output_lane _ _ _ (by simp only [LeanVrf.batchSize, LeanVrf.valueBytes]; omega)).symm

theorem secretBatch_length (seed : Bytes) (batch : ℕ) :
    (LeanVrf.secretBatch seed batch).length = 40960 := by
  rw [LeanVrf.secretBatch, shake256_eq, run_shake256, List.length_map, List.length_range]
  rfl

/-- Secret `j` of a batch is five words of its stream. -/
theorem secret_words (seed : Bytes) (batch j : ℕ) (hj : j < 1024) :
    (LeanVrf.secret seed (1024 * batch + j)).length = 40 ∧ ∀ i < 5,
      littleEndianLane (LeanVrf.secret seed (1024 * batch + j)) i =
        littleEndianLane (LeanVrf.secretBatch seed batch) (5 * j + i) := by
  have e : LeanVrf.secret seed (1024 * batch + j) =
      ((LeanVrf.secretBatch seed batch).drop (40 * j)).take 40 := by
    simp only [LeanVrf.secret, LeanVrf.batchSize, LeanVrf.valueBytes]
    rw [show (1024 * batch + j) / 1024 = batch by omega,
      show (1024 * batch + j) % 1024 * 40 = 40 * j by omega]
  rw [e]
  refine ⟨by rw [List.length_take, List.length_drop, secretBatch_length]; omega,
    fun i hi ↦ lane_congr fun t ht ↦ ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop,
    List.getD_eq_getElem?_getD]
  exact congrArg (fun n ↦ (LeanVrf.secretBatch seed batch)[n]?.getD 0) (by omega)

/-! ### Numbers as words -/

theorem word_ofNat (x : Std.U64) : word x = UInt64.ofNat x.val :=
  UInt64.toNat_inj.1 (Nat.mod_eq_of_lt x.bv.isLt).symm

/-- The little-endian bytes of a number are those of its word. -/
theorem littleEndian_word (n : ℕ) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, LeanVrf.littleEndian 8 n = [b0, b1, b2, b3, b4, b5, b6, b7] ∧
      UInt64.ofNat n = pack b0 b1 b2 b3 b4 b5 b6 b7 := by
  refine ⟨_, _, _, _, _, _, _, _, rfl, ?_⟩
  refine (pack_of_word (UInt64.ofNat n)).trans (packF_congr
    (g := fun i ↦ UInt8.ofNat ((n >>> (8 * i)) % 256)) fun k hk ↦ ?_)
  refine UInt8.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun t ht ↦ ?_)
  rw [UInt64.toBitVec_toUInt8, BitVec.getLsbD_setWidth, decide_eq_true ht, Bool.true_and,
    shr_bit _ _ _ (by omega)]
  change (BitVec.ofNat 64 n).getLsbD _ = (BitVec.ofNat 8 _).getLsbD _
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, decide_eq_true ht,
    decide_eq_true (by omega : 8 * k + t < 64), Bool.true_and, Bool.true_and,
    show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and,
    Nat.testBit_shiftRight]

/-! ### The block -/

private theorem entries {α : Type} (z a0 a1 a2 a3 a4 a5 a6 l : α) :
    (((((((((Array.repeat 25#usize z).set 0#usize a0).set 1#usize a1).set 2#usize a2).set
      3#usize a3).set 4#usize a4).set 5#usize a5).set 6#usize a6).set 16#usize l).val =
      [a0, a1, a2, a3, a4, a5, a6, z, z, z, z, z, z, z, z, z, l, z, z, z, z, z, z, z, z] := by
  simp only [Array.set_val_eq, Array.repeat_val, UScalar.ofNatCore_val_eq]
  rfl

private theorem word_or (x y : Std.U64) : word (x ||| y) = word x ||| word y := rfl

private theorem last_word : vrf_lanes.LAST ⦃ c => word c = pack 0 0 0 0 0 0 0 0x80 ⦄ := by
  rw [vrf_lanes.LAST]
  refine WP.spec_mono (word_shl _ _ 56 (by simp) (by decide)) fun c hc ↦ ?_
  rw [hc]
  decide

private theorem first_word : (vrf_lanes.FIRST <<< 16#i32 : Result Std.U64) ⦃ c =>
    word c = pack 0 0 0x1f 0 0 0 0 0 ⦄ := by
  rw [vrf_lanes.FIRST]
  refine WP.spec_mono (word_shl _ _ 16 (by simp) (by decide)) fun c hc ↦ ?_
  rw [hc]
  decide

/-- `"VRF_SECR"`. -/
private theorem domain_word : word (core.num.U64.from_le_bytes (Array.make 8#usize [
    86#u8, 82#u8, 70#u8, 95#u8, 83#u8, 69#u8, 67#u8, 82#u8])) =
    pack 0x56 0x52 0x46 0x5f 0x53 0x45 0x43 0x52 := by
  rw [u64_from_le_bytes]; rfl

/-- `"ET"`. -/
private theorem domain_end : word (UScalar.cast .U64 (core.num.U16.from_le_bytes
    (Array.make 2#usize [69#u8, 84#u8]))) = pack 0x45 0x54 0 0 0 0 0 0 := by
  have h (a : Array Std.U8 2#usize) :
      word (UScalar.cast .U64 (core.num.U16.from_le_bytes a)) = littleEndianLane (bytes a.val) 0 := by
    rw [bytes_eq_map, ← fromLEBytes_eq (w := 16) _ (by simp) (by decide)]
    rfl
  rw [h]; rfl

/-- The bytes of a seed, and its lanes. -/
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

attribute [local irreducible] pack

/-- The words of the message. -/
private theorem message_words
    (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25
      s26 s27 s28 s29 s30 s31 b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    let Z := pack 0 0 0 0 0 0 0 0
    blockWords 0x1f (LeanVrf.secretDomain ++
        [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18,
          s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31] ++
        [b0, b1, b2, b3, b4, b5, b6, b7]) =
      [pack 0x56 0x52 0x46 0x5f 0x53 0x45 0x43 0x52, pack 0x45 0x54 s0 s1 s2 s3 s4 s5,
        pack s6 s7 s8 s9 s10 s11 s12 s13, pack s14 s15 s16 s17 s18 s19 s20 s21,
        pack s22 s23 s24 s25 s26 s27 s28 s29, pack s30 s31 b0 b1 b2 b3 b4 b5,
        pack b6 b7 0x1f 0 0 0 0 0, Z, Z, Z, Z, Z, Z, Z, Z, Z, pack 0 0 0 0 0 0 0 0x80,
        Z, Z, Z, Z, Z, Z, Z, Z] := by
  rw [blockWords_eq _ _ (by simp [LeanVrf.secretDomain])]
  rfl

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- Lane `k` of `s` gives next the word `n` of the stream of a batch. The state is the one that `at` words
were read of, `p` permutations after the state `s0` that holds the message. -/
def StreamAt (s : vrf_lanes.Secrets S) (k : ℕ) (seed : Bytes) (batch n : ℕ) : Prop :=
  ∃ s0 p, keccakF1600 s0 = absorbed 0x1f (secretMessage seed batch) ∧
    n + 17 = 17 * p + s.at.val ∧ K.state s.state k = keccakF1600^[p] s0

/-- `secrets` starts the stream of the batch in each lane. -/
theorem secrets.spec (seed : Bytes) (hs : seed.length = 32) (words : Array Std.U64 4#usize)
    (hw : ∀ c < 4, word words.val[c]! = littleEndianLane seed c) (batches : S) :
    vrf_lanes.secrets L words batches ⦃ s => s.at.val ≤ 17 ∧ ∀ k < K.width, ∀ batch,
      K.lane batches k = UInt64.ofNat batch → StreamAt K s k seed batch 0 ⦄ := by
  unfold vrf_lanes.secrets
  refine WP.spec_bind (K.splat _) fun zero hzero ↦ ?_
  simp (disch := simp) only [lift, bind_ok, index_eq, update_eq]
  refine WP.spec_bind (K.splat _) fun t1 h1 ↦ ?_
  refine WP.spec_bind (word_shl _ _ 16 (by simp) (by decide)) fun c1 hc1 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t2 h2 ↦ ?_
  refine WP.spec_bind (word_shr _ _ 48 (by simp) (by decide)) fun c2 hc2 ↦ ?_
  refine WP.spec_bind (word_shl _ _ 16 (by simp) (by decide)) fun c3 hc3 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t3 h3 ↦ ?_
  refine WP.spec_bind (word_shr _ _ 48 (by simp) (by decide)) fun c4 hc4 ↦ ?_
  refine WP.spec_bind (word_shl _ _ 16 (by simp) (by decide)) fun c5 hc5 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t4 h4 ↦ ?_
  refine WP.spec_bind (word_shr _ _ 48 (by simp) (by decide)) fun c6 hc6 ↦ ?_
  refine WP.spec_bind (word_shl _ _ 16 (by simp) (by decide)) fun c7 hc7 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t5 h5 ↦ ?_
  refine WP.spec_bind (word_shr _ _ 48 (by simp) (by decide)) fun c8 hc8 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t6 h6 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t7 h7 ↦ ?_
  refine WP.spec_bind (K.xor _ _) fun t8 h8 ↦ ?_
  refine WP.spec_bind (K.shr _ _ (by simp)) fun t9 h9 ↦ ?_
  refine WP.spec_bind first_word fun c9 hc9 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t10 h10 ↦ ?_
  refine WP.spec_bind (K.xor _ _) fun t11 h11 ↦ ?_
  refine WP.spec_bind last_word fun c10 hc10 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t12 h12 ↦ ?_
  have hr : vrf_lanes.RATE_WORDS.val = 17 := by rw [vrf_lanes.RATE_WORDS]; rfl
  rw [WP.spec_ok]
  refine ⟨hr.le, fun k hk batch hb ↦ ⟨_, 0, absorbed_block K _ k 0x1f (secretMessage seed batch)
    ?_ ?_, by rw [hr], rfl⟩⟩
  · simp only [secretMessage, List.length_append, hs, LeanVrf.secretDomain, LeanVrf.littleEndian,
      List.length_map, List.length_range, List.length_cons, List.length_nil]
    decide
  simp only [entries, secretMessage]
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19,
    s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, rfl, m0, m1, m2, m3⟩ := seed_lanes
    seed hs
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hle, hbw⟩ := littleEndian_word batch
  have w0 := hw 0 (by decide)
  have w1 := hw 1 (by decide)
  have w2 := hw 2 (by decide)
  have w3 := hw 3 (by decide)
  have hz := (hzero k hk).trans word_zero
  simp only [List.map_cons, List.map_nil, UScalar.ofNatCore_val_eq, hz, h1 k hk, h2 k hk, h3 k hk,
    h4 k hk, h5 k hk, h6 k hk, h7 k hk, h8 k hk, h9 k hk, h10 k hk, h11 k hk, h12 k hk, word_or,
    hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, w0, w1, w2, w3, m0, m1, m2, m3, hb, hbw,
    domain_word, domain_end, pack_xor, pack_or, pack_shl16, pack_shr48, UInt8.xor_zero,
    UInt8.zero_xor, UInt8.or_zero, UInt8.zero_or]
  rw [hle]
  exact (message_words ..).symm

/-- One word, after a permutation if the block is used up. -/
private theorem refill (s : vrf_lanes.Secrets S) (h : s.at.val ≤ 17) :
    (if s.at = vrf_lanes.RATE_WORDS then do
        let a ← kernels.permute L s.state
        ok (a, 0#usize)
      else ok (s.state, s.at)) ⦃ r => r.2.val < 17 ∧ ∀ k < K.width, ∀ seed batch n,
        StreamAt K s k seed batch n → StreamAt K ⟨r.1, r.2⟩ k seed batch n ⦄ := by
  have hr : vrf_lanes.RATE_WORDS.val = 17 := by rw [vrf_lanes.RATE_WORDS]; rfl
  by_cases e : s.at = vrf_lanes.RATE_WORDS
  · rw [ite_eq_left e]
    refine WP.spec_bind (permute.spec K _) fun a ha ↦ ?_
    rw [WP.spec_ok]
    refine ⟨by simp, fun k hk seed batch n ⟨s0, p, h0, hn, hp⟩ ↦ ⟨s0, p + 1, h0, ?_, ?_⟩⟩
    · rw [e, hr] at hn
      simp only [UScalar.ofNatCore_val_eq]
      omega
    · rw [ha k hk, hp, Function.iterate_succ_apply']
  · rw [ite_eq_right e, WP.spec_ok]
    refine ⟨?_, fun k _ seed batch n h ↦ h⟩
    have : s.at.val ≠ 17 := fun h ↦ e (UScalar.eq_of_val_eq (h.trans hr.symm))
    change s.at.val < 17
    omega

theorem next_loop.spec (n : ℕ) : ∀ (s : vrf_lanes.Secrets S) (out : Array S 5#usize)
    (i : Std.Usize), i.val + n = 5 → s.at.val ≤ 17 →
    vrf_lanes.next_loop L s out i ⦃ r => r.2.at.val ≤ 17 ∧ (∀ q < i.val, r.1.val[q]! = out.val[q]!) ∧
      ∀ k < K.width, ∀ seed batch m, m + n ≤ 5120 → StreamAt K s k seed batch m →
        StreamAt K r.2 k seed batch (m + n) ∧ ∀ q < n, K.lane r.1.val[i.val + q]! k =
          littleEndianLane (LeanVrf.secretBatch seed batch) (m + q) ⦄ := by
  induction n with
  | zero =>
    intro s out i hi hs
    rw [vrf_lanes.next_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨hs, fun q _ ↦ rfl, fun k _ seed batch m _ h ↦ ⟨h, fun q hq ↦ by omega⟩⟩
  | succ n ih =>
    intro s out i hi hs
    rw [vrf_lanes.next_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (refill K s hs) ?_
    rintro ⟨a, i1⟩ ⟨h17, ha⟩
    replace h17 : i1.val < 17 := h17
    refine WP.spec_bind (index.spec a i1 (by simp; omega)) fun t ht ↦ ?_
    refine WP.spec_bind (update.spec out i t (by simp; omega)) fun out1 ho ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i2 hi2 ↦ ?_
    replace hi2 : i2.val = i1.val + 1 := hi2
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i3 hi3 ↦ ?_
    replace hi3 : i3.val = i.val + 1 := hi3
    refine WP.spec_mono (ih ⟨a, i2⟩ out1 i3 (by omega) (by simp only; omega)) fun r ⟨r1, r2, r3⟩ ↦
      ⟨r1, fun q hq ↦ ?_, fun k hk seed batch m hm h ↦ ?_⟩
    · rw [r2 q (by omega), ho, ite_eq_right (by omega)]
    obtain ⟨s0, p, h0, hn, hp⟩ := ha k hk seed batch m h
    simp only at hn hp
    obtain ⟨u, v⟩ := r3 k hk seed batch (m + 1) (by omega) ⟨s0, p, h0, by simp only; omega, hp⟩
    refine ⟨by rwa [show m + (n + 1) = m + 1 + n by omega], fun q hq ↦ ?_⟩
    rcases q with _ | q
    · rw [Nat.add_zero, r2 _ (by omega), ho, ite_eq_left rfl, ht, Nat.add_zero,
        secretBatch_lane _ _ _ (by omega), ← h0, ← Function.iterate_succ_apply,
        show (m / 17).succ = p by omega, ← hp, show m % 17 = i1.val by omega]
      exact (lane_ofFn K a k _ (by omega)).symm
    · have := v q (by omega)
      rwa [hi3, show i.val + 1 + q = i.val + (q + 1) by omega,
        show m + 1 + q = m + (q + 1) by omega] at this

/-- `next` gives secret `j` of the batch in each lane, and goes on to the one after it. -/
theorem next.spec (s : vrf_lanes.Secrets S) (h : s.at.val ≤ 17) :
    vrf_lanes.next L s ⦃ r => r.2.at.val ≤ 17 ∧ ∀ k < K.width, ∀ seed batch j, j < 1024 →
      StreamAt K s k seed batch (5 * j) →
        LaneHolds K r.1 k (LeanVrf.secret seed (1024 * batch + j)) ∧
          StreamAt K r.2 k seed batch (5 * (j + 1)) ⦄ := by
  unfold vrf_lanes.next
  refine WP.spec_bind (K.splat _) fun zero _ ↦ ?_
  refine WP.spec_mono (next_loop.spec K 5 s _ 0#usize rfl h) fun r ⟨r1, _, r3⟩ ↦
    ⟨r1, fun k hk seed batch j hj hs ↦ ?_⟩
  obtain ⟨u, v⟩ := r3 k hk seed batch _ (by omega) hs
  obtain ⟨hl, hw⟩ := secret_words seed batch j hj
  refine ⟨⟨hl, fun i hi ↦ ?_⟩, u⟩
  rw [hw i hi, ← v i hi]
  exact congrArg (fun q ↦ K.lane r.1.val[q]! k) (Nat.zero_add i).symm

end libxmss.Proofs.Vrf
