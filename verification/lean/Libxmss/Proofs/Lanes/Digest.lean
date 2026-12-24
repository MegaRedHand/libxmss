import Libxmss.Proofs.Lanes.Search.Block
import Libxmss.Proofs.Wots.Digits

/-! # The message digest, lane by lane

Lane `k` of `digest` holds the truncated Keccak-256 of the message in lane `k` of its block, under
the randomizer in lane `k`. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Keccak

namespace libxmss.Proofs

open Search Hash Wots

/-- The words 2 to 16 of a digest's block: the padded message, with zeros for the randomizer's last
four bytes. Words 0 and 1 belong to the randomizer. -/
def BlockHolds (w : ℕ → UInt64) (P root : Bytes) (e : ℕ) (m : Bytes) : Prop :=
  P.length = 20 ∧ root.length = 20 ∧ m.length = 40 ∧
    (List.range 15).flatMap (fun i ↦ wordBytes (w (i + 2))) =
      List.replicate 4 0 ++ (P ++ root ++ Spec.FRAME ++ m ++ Spec.be 4 e) ++
        ([0x01] ++ List.replicate 10 0 ++ [0x80])

/-- The 20 bytes whose digits are the specification's. -/
def digestOf (P root : Bytes) (e : ℕ) (m R : Bytes) : Bytes :=
  (run (Spec.keccak256 (R ++ P ++ root ++ Spec.FRAME ++ m ++ Spec.be 4 e))).take 20

/-- The specification's digits are those of `digestOf`. -/
theorem digits_eq (P root : Bytes) (e : ℕ) (m R : Bytes) :
    run (Spec.digits P root e m R) = (List.range 80).map (digit (digestOf P root e m R)) := by
  simp only [Spec.digits, run_bind, run_pure, digestOf]
  refine List.map_congr_left fun k hk ↦ ?_
  have hk : k < 80 := List.mem_range.1 hk
  simp only [digit, List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [ite_eq_left (by omega)]

/-- `digest_block` writes the block of a message. -/
theorem digest_block.spec (p root : Array Std.U8 20#usize) (m : Array Std.U8 40#usize)
    (e : Std.U32) :
    lanes.digest_block p root m e ⦃ b => BlockHolds (fun i ↦ word b.val[i]!) (bytes p.val)
      (bytes root.val) e.val (bytes m.val) ⦄ := by
  have hF : hash.FRAME.to_slice.val = hash.FRAME.val := Array.val_to_slice _
  have hM : m.to_slice.val = m.val := Array.val_to_slice _
  rw [lanes.digest_block]
  refine WP.spec_bind (words_of.spec p) fun p1 hp ↦ ?_
  refine WP.spec_bind (words_of.spec root) fun r1 hr ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec p1 0#usize (by simp)) fun p0 e0 ↦ ?_
  refine WP.spec_bind (shl32.spec _) fun i1 h1 ↦ ?_
  refine WP.spec_bind (shr32.spec _) fun i2 h2 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec p1 1#usize (by simp)) fun q1 e1 ↦ ?_
  refine WP.spec_bind (shl32.spec _) fun i4 h4 ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (shr32.spec _) fun i6 h6 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec p1 2#usize (by simp)) fun q2 e2 ↦ ?_
  refine WP.spec_bind (shl32.spec _) fun i8 h8 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec r1 0#usize (by simp)) fun r0 f0 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec r1 1#usize (by simp)) fun s1 f1 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec r1 2#usize (by simp)) fun s2 f2 ↦ ?_
  refine WP.spec_bind (word_at_bytes _ 0#usize (by simp)) fun i13 h13 ↦ ?_
  refine WP.spec_bind (shl32.spec _) fun i14 h14 ↦ ?_
  refine WP.spec_bind (word_at_bytes _ 4#usize (by simp)) fun i16 h16 ↦ ?_
  refine WP.spec_bind (word_at_bytes _ 12#usize (by simp)) fun i17 h17 ↦ ?_
  refine WP.spec_bind (word_at_bytes _ 0#usize (by simp)) fun i18 h18 ↦ ?_
  refine WP.spec_bind (word_at_bytes _ 8#usize (by simp)) fun i19 h19 ↦ ?_
  refine WP.spec_bind (word_at_bytes _ 16#usize (by simp)) fun i20 h20 ↦ ?_
  refine WP.spec_bind (word_at_bytes _ 24#usize (by simp)) fun i21 h21 ↦ ?_
  refine WP.spec_bind (word_at_bytes _ 32#usize (by simp)) fun i22 h22 ↦ ?_
  refine WP.spec_bind (swap.spec e) fun i23 h23 ↦ ?_
  refine WP.spec_bind (shl32.spec _) fun i24 h24 ↦ ?_
  refine WP.spec_bind last_word.spec fun i26 h26 ↦ ?_
  have h23 := (congrArg wordBytes h23).trans (wordBytes_field _)
  have g : ∀ (w : Array Std.U64 3#usize) (i : ℕ) (hi : i < w.val.length), w.val[i]! = w.val[i] :=
    fun w i hi ↦ getElem!_pos w.val i hi
  obtain ⟨hp, hp2⟩ := hp
  obtain ⟨hr, hr2⟩ := hr
  rw [g p1 0 (by simp), g p1 1 (by simp), g p1 2 (by simp)] at hp
  rw [g r1 0 (by simp), g r1 1 (by simp), g r1 2 (by simp)] at hr
  rw [g r1 2 (by simp)] at hr2
  replace e0 : p0 = p1.val[0] := e0
  replace e1 : q1 = p1.val[1] := e1
  replace e2 : q2 = p1.val[2] := e2
  replace f0 : r0 = r1.val[0] := f0
  replace f1 : s1 = r1.val[1] := f1
  replace f2 : s2 = r1.val[2] := f2
  rw [← e0, ← e1, ← e2] at hp
  rw [← f0, ← f1, ← f2] at hr
  rw [← f2] at hr2
  have w4 := (congrArg wordBytes (word_or i2 i4)).trans
    (wordBytes_or_halves (by simp) (by simp) h2 h4)
  have w6 := (congrArg wordBytes (word_or i6 i8)).trans
    (wordBytes_or_halves (by simp) (by simp) h6 h8)
  have w12 := (congrArg wordBytes (word_or s2 i14)).trans
    (wordBytes_or_halves (by simp) (by simp) (wordBytes_take_append _ hr2) h14)
  have w23 := (congrArg wordBytes (word_or i23 i24)).trans
    (wordBytes_or_halves (by simp) (by simp) h23 h24)
  rw [hF, FRAME_spec] at h13 h16 h17
  rw [hM] at h18 h19 h20 h21 h22
  rw [WP.spec_ok]
  refine ⟨by simp, by simp, by simp, ?_⟩
  have hf : Spec.FRAME = Spec.FRAME.take 4 ++ ((Spec.FRAME.drop 4).take 8 ++
      (Spec.FRAME.drop 12).take 8) := by decide +kernel
  have hm : bytes m.val = (bytes m.val).take 8 ++ (((bytes m.val).drop 8).take 8 ++
      (((bytes m.val).drop 16).take 8 ++ (((bytes m.val).drop 24).take 8 ++
        ((bytes m.val).drop 32).take 8))) := by
    rw [List.take_of_length_le (l := (bytes m.val).drop 32) (by simp), ← cut_eight 24,
      ← cut_eight 16, ← cut_eight 8, List.take_append_drop]
  have h1' : (wordBytes (word 1#u64)).take 4 = [1, 0, 0, 0] := by decide
  rw [hp, hr, hf, hm]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
    List.flatMap_singleton, Array.make_val, List.getElem!_cons_succ, List.getElem!_cons_zero]
  have h13 : (wordBytes (word i13)).take 4 = Spec.FRAME.take 4 := by
    rw [h13, List.take_take]; rfl
  have h18 : wordBytes (word i18) = (bytes m.val).take 8 := h18
  rw [h1, w4, w6, w12, h13, h16, h17, h18, h19, h20, h21, h22, w23, h1', h26, valueBytes_cut,
    valueBytes]
  simp only [List.append_assoc]
  rfl

/-- The words of a digest's state. -/
theorem digest_words {w : ℕ → UInt64} {P root m R : Bytes} {e : ℕ} {x y z : UInt64}
    (hw : BlockHolds w P root e m) (hR : R = valueBytes x y z) (hz : z.toNat < 2 ^ 32) :
    wordBytes x ++ (wordBytes y ++ (wordBytes (z ^^^ w 2) ++
      (List.range 14).flatMap fun i ↦ wordBytes (w (i + 3)))) =
      (R ++ P ++ root ++ Spec.FRAME ++ m ++ Spec.be 4 e) ++
        ([0x01] ++ List.replicate 10 0 ++ [0x80]) := by
  obtain ⟨-, -, -, h⟩ := hw
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map] at h
  have h4 := congrArg (List.take 4) h
  have h8 := congrArg (List.drop 4) h
  rw [List.take_append_of_le_length (by simp), List.append_assoc, List.take_left' (by simp)] at h4
  rw [List.drop_append_of_le_length (by simp), List.append_assoc, List.drop_left' (by simp)] at h8
  have e2 : wordBytes (z ^^^ w 2) = (wordBytes z).take 4 ++ (wordBytes (w 2)).drop 4 := by
    refine wordBytes_xor_halves (by simp) (by simp) (wordBytes_take_append z hz) ?_
    rw [← h4]; exact (List.take_append_drop 4 _).symm
  rw [e2, hR, valueBytes]
  simp only [List.append_assoc] at h8 ⊢
  rw [← h8]

/-- Every lane of `digest` holds the digest of its message under its randomizer. -/
theorem digest.spec {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)
    (block : Array S 17#usize) (r : Array S 3#usize) :
    lanes.digest L block r ⦃ d => ∀ k < K.width, ∀ (P root m R : Bytes) (e : ℕ),
      BlockHolds (fun i ↦ K.lane block.val[i]! k) P root e m → K.Holds r k R →
      K.Holds d k (digestOf P root e m R) ⦄ := by
  rw [lanes.digest]
  refine WP.spec_bind (K.splat 0#u64) fun t ht ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec r 0#usize (by simp)) fun r0 g0 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 0#usize _ (by simp)) fun a0 u0 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec r 1#usize (by simp)) fun r1 g1 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 1#usize _ (by simp)) fun a1 u1 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec r 2#usize (by simp)) fun r2 g2 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 2#usize (by simp)) fun b2 h2 ↦ ?_
  refine WP.spec_bind (K.xor r2 b2) fun x hx ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 2#usize _ (by simp)) fun a2 u2 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 3#usize (by simp)) fun b3 h3 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 3#usize _ (by simp)) fun a3 u3 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 4#usize (by simp)) fun b4 h4 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 4#usize _ (by simp)) fun a4 u4 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 5#usize (by simp)) fun b5 h5 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 5#usize _ (by simp)) fun a5 u5 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 6#usize (by simp)) fun b6 h6 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 6#usize _ (by simp)) fun a6 u6 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 7#usize (by simp)) fun b7 h7 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 7#usize _ (by simp)) fun a7 u7 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 8#usize (by simp)) fun b8 h8 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 8#usize _ (by simp)) fun a8 u8 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 9#usize (by simp)) fun b9 h9 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 9#usize _ (by simp)) fun a9 u9 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 10#usize (by simp)) fun b10 h10 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 10#usize _ (by simp)) fun a10 u10 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 11#usize (by simp)) fun b11 h11 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 11#usize _ (by simp)) fun a11 u11 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 12#usize (by simp)) fun b12 h12 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 12#usize _ (by simp)) fun a12 u12 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 13#usize (by simp)) fun b13 h13 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 13#usize _ (by simp)) fun a13 u13 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 14#usize (by simp)) fun b14 h14 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 14#usize _ (by simp)) fun a14 u14 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 15#usize (by simp)) fun b15 h15 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 15#usize _ (by simp)) fun a15 u15 ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec block 16#usize (by simp)) fun b16 h16 ↦ ?_
  refine WP.spec_bind (Array.update_spec _ 16#usize _ (by simp)) fun a16 u16 ↦ ?_
  refine WP.spec_mono (lanes_hash.spec K a16) fun d hd k hk P root m R e hB hR ↦ ?_
  have ha : a16.val = [r0, r1, x, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16,
      t, t, t, t, t, t, t, t] := by
    rw [u16, u15, u14, u13, u12, u11, u10, u9, u8, u7, u6, u5, u4, u3, u2, u1, u0]
    simp only [Array.set_val_eq, Array.repeat_val]
    rfl
  have q2 : block.val[2]! = b2 := by rw [h2]; exact getElem!_pos block.val 2 (by simp)
  have q3 : block.val[3]! = b3 := by rw [h3]; exact getElem!_pos block.val 3 (by simp)
  have q4 : block.val[4]! = b4 := by rw [h4]; exact getElem!_pos block.val 4 (by simp)
  have q5 : block.val[5]! = b5 := by rw [h5]; exact getElem!_pos block.val 5 (by simp)
  have q6 : block.val[6]! = b6 := by rw [h6]; exact getElem!_pos block.val 6 (by simp)
  have q7 : block.val[7]! = b7 := by rw [h7]; exact getElem!_pos block.val 7 (by simp)
  have q8 : block.val[8]! = b8 := by rw [h8]; exact getElem!_pos block.val 8 (by simp)
  have q9 : block.val[9]! = b9 := by rw [h9]; exact getElem!_pos block.val 9 (by simp)
  have q10 : block.val[10]! = b10 := by rw [h10]; exact getElem!_pos block.val 10 (by simp)
  have q11 : block.val[11]! = b11 := by rw [h11]; exact getElem!_pos block.val 11 (by simp)
  have q12 : block.val[12]! = b12 := by rw [h12]; exact getElem!_pos block.val 12 (by simp)
  have q13 : block.val[13]! = b13 := by rw [h13]; exact getElem!_pos block.val 13 (by simp)
  have q14 : block.val[14]! = b14 := by rw [h14]; exact getElem!_pos block.val 14 (by simp)
  have q15 : block.val[15]! = b15 := by rw [h15]; exact getElem!_pos block.val 15 (by simp)
  have q16 : block.val[16]! = b16 := by rw [h16]; exact getElem!_pos block.val 16 (by simp)
  have p0 : r.val[0]! = r0 := by rw [g0]; exact getElem!_pos r.val 0 (by simp)
  have p1 : r.val[1]! = r1 := by rw [g1]; exact getElem!_pos r.val 1 (by simp)
  have p2 : r.val[2]! = r2 := by rw [g2]; exact getElem!_pos r.val 2 (by simp)
  obtain ⟨hR1, hR2⟩ := hR
  rw [p0, p1, p2] at hR1
  rw [p2] at hR2
  have hw := digest_words hB hR1 hR2
  obtain ⟨hP, hroot, hm, -⟩ := hB
  have hRl : R.length = 20 := by rw [hR1]; simp [valueBytes]
  have hD : (R ++ P ++ root ++ Spec.FRAME ++ m ++ Spec.be 4 e).length = 124 := by
    have : Spec.FRAME.length = 20 := by decide +kernel
    simp [hRl, hP, hroot, hm, this]
  have key := keccak256_words _ hD (keccakF1600 (K.state a16 k)) ?_
  · rw [digestOf, key]; exact hd k hk
  refine congrArg keccakF1600 (state_eq K a16 k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha
    (ht k hk) (Eq.trans ?_ hw))
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add,
    Nat.reduceAdd, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, hx k hk,
    List.append_assoc]

end libxmss.Proofs
