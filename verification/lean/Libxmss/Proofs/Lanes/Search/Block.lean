import Libxmss.Proofs.Lanes.Search.Words

/-! # One padded block

The Keccak-256 of a message of 124 bytes, from the 17 words of its padded block. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Keccak

namespace libxmss.Proofs.Search

open Hash Wots

/-- The last word of a padded block. -/
theorem last_word.spec : lanes.LAST ⦃ r => wordBytes (word r) = List.replicate 7 0 ++ [0x80] ⦄ := by
  rw [lanes.LAST]
  refine WP.spec_mono (U64.ShiftLeft_IScalar_spec 128#u64 56#i32 (by simp) (by simp)) fun r hr ↦ ?_
  have h : r.val = 2 ^ 63 := by
    rw [hr.1, show (56#i32).toNat = 56 by decide, show (128#u64).val = 128 by decide,
      show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
    decide
  rw [wordBytes_eq, word_toNat, h]
  decide

/-- A list cut into a first piece and pieces of eight. -/
theorem cut_eight (a : ℕ) (l : Bytes) :
    l.drop a = (l.drop a).take 8 ++ l.drop (a + 8) := by
  rw [← List.drop_drop, List.take_append_drop]

/-- A value cut every four bytes. -/
theorem valueBytes_cut (x y z : UInt64) : valueBytes x y z = (wordBytes x).take 4 ++
    ((wordBytes x).drop 4 ++ ((wordBytes y).take 4 ++ ((wordBytes y).drop 4 ++
      (wordBytes z).take 4))) := by
  rw [← List.append_assoc (List.take 4 (wordBytes y)), List.take_append_drop,
    ← List.append_assoc (List.take 4 (wordBytes x)), List.take_append_drop, valueBytes,
    List.append_assoc]

/-- Changing an element of the second list. -/
theorem modify_append (a b : Bytes) (n : ℕ) (f : UInt8 → UInt8) :
    (a ++ b).modify (a.length + n) f = a ++ b.modify n f := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.length_cons, Nat.add_right_comm, List.cons_append, List.modify_succ_cons, ih,
      List.cons_append]

/-- The padding of a message of 124 bytes. -/
theorem padBlock_eq (D : Bytes) (h : D.length = 124) :
    padBlock padFirst D = D ++ ([0x01] ++ List.replicate 10 0 ++ [0x80]) := by
  have e1 := modify_append D (List.replicate 12 0) 0 (· ^^^ padFirst)
  have e2 := modify_append D ((List.replicate 12 0).modify 0 (· ^^^ padFirst)) 11 (· ^^^ padLast)
  rw [Nat.add_zero] at e1
  rw [padBlock, h, show rate - 124 = 12 from rfl, show rate - 1 = 124 + 11 from rfl, ← h, e1, e2]
  congr 1

/-- The digest of a message of 124 bytes, in the words of the permuted state. -/
theorem keccak256_words (D : Bytes) (h : D.length = 124) (s : Model.KeccakState)
    (hs : s = keccakF1600 (xorBlock (Vector.replicate 25 0)
      (D ++ ([0x01] ++ List.replicate 10 0 ++ [0x80])))) :
    (run (Spec.keccak256 D)).take 20 = valueBytes (lane s 0) (lane s 1) (lane s 2) := by
  have e : run (absorbWith Model.queryPermutation 0x01 0 (Vector.replicate 25 0) D) = s := by
    rw [absorbWith, absorbBlockWith, run_query, hs, ← padBlock_eq D h]
    rfl
  rw [run_keccak256, h, show 124 / 136 = 0 from rfl, e]
  simp only [valueBytes, wordBytes, List.range_succ, List.range_zero]
  rfl

/-- `low_half` keeps the four low bytes. -/
theorem low_half.spec {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L) (x : S) :
    lanes.low_half L x ⦃ r => ∀ k < K.width,
      wordBytes (K.lane r k) = (wordBytes (K.lane x k)).take 4 ++ List.replicate 4 0 ⦄ := by
  rw [lanes.low_half]
  refine WP.spec_bind (K.shl x 32#u32 (by simp)) fun y hy ↦ ?_
  refine WP.spec_mono (K.shr y 32#u32 (by simp)) fun r hr k hk ↦ ?_
  rw [hr k hk, hy k hk]
  change wordBytes ((K.lane x k <<< (32 : ℕ).toUInt64) >>> (32 : ℕ).toUInt64) = _
  rw [wordBytes_shr, wordBytes_shl, List.drop_left' (by simp)]

/-- `hash` returns the first 20 bytes of the permuted state. -/
theorem lanes_hash.spec {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)
    (a : Array S 25#usize) :
    lanes.hash L a ⦃ r => ∀ k < K.width,
      let s := keccakF1600 (K.state a k)
      K.Holds r k (valueBytes (lane s 0) (lane s 1) (lane s 2)) ⦄ := by
  rw [lanes.hash]
  refine WP.spec_bind (permute_first.spec K a) fun a1 h ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec a1 0#usize (by simp)) fun x hx ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec a1 1#usize (by simp)) fun y hy ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec a1 2#usize (by simp)) fun z hz ↦ ?_
  refine WP.spec_bind (low_half.spec K z) fun t ht ↦ ?_
  rw [WP.spec_ok]
  intro k hk s
  have h0 := h k hk 0 (by decide)
  have h1 := h k hk 1 (by decide)
  have h2 := h k hk 2 (by decide)
  rw [getElem!_pos a1.val 0 (by simp)] at h0
  rw [getElem!_pos a1.val 1 (by simp)] at h1
  rw [getElem!_pos a1.val 2 (by simp)] at h2
  have hx : K.lane x k = lane s 0 := by rw [hx]; exact h0
  have hy : K.lane y k = lane s 1 := by rw [hy]; exact h1
  have hz : K.lane z k = lane s 2 := by rw [hz]; exact h2
  have ht := ht k hk
  refine ⟨?_, toNat_lt_of_wordBytes (by simp) ht⟩
  simp only [Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ, valueBytes]
  rw [ht, hx, hy, hz, List.take_left' (by simp)]

/-- A state whose first 17 lanes spell the block `l`, the others being zero. -/
theorem state_eq {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)
    (a : Array S 25#usize) (k : ℕ) (l : Bytes)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 t : S)
    (ha : a.val = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16,
      t, t, t, t, t, t, t, t]) (ht : K.lane t k = 0)
    (hl : [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16].flatMap
      (fun x ↦ wordBytes (K.lane x k)) = l) :
    K.state a k = xorBlock (Vector.replicate 25 0) l := by
  have hl := eq_littleEndianLane 17 (fun i ↦ K.lane a.val[i]! k) l (by rw [← hl, ha]; rfl)
  refine Vector.ext fun i hi ↦ ?_
  simp only [Lawful.state, xorBlock, Vector.getElem_ofFn]
  rw [lane_eq _ i hi, Vector.getElem_replicate, UInt64.zero_xor]
  by_cases h17 : i < 17
  · rw [ite_eq_left h17, ← hl i h17]
  · rw [ite_eq_right h17, ha]
    have h : ∀ j < 25, 17 ≤ j → [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13,
        x14, x15, x16, t, t, t, t, t, t, t, t][j]! = t := by
      intro j h1 h2
      interval_cases j <;> rfl
    rw [h i hi (by omega), ht]

end libxmss.Proofs.Search
