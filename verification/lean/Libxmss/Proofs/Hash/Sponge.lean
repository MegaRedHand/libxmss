import Libxmss.Proofs.Run

/-! # The specification's sponge, one byte at a time

The specification absorbs and squeezes whole blocks. Here the same sponge works byte by byte, as the
Rust does, and is proven equal to the specification's. -/

open leanXMSS leanXMSS.Spec leanXMSS.Model leanXMSS.Keccak

namespace libxmss.Proofs.Hash

/-! ### Bits of lanes -/

/-- Bit `t` of a lane shifted left by `n` is its bit `t - n`. -/
theorem shl_bit (x : UInt64) (n t : ℕ) (hn : n < 64) (ht : t < 64) :
    (x <<< n.toUInt64).toBitVec.getLsbD t = (decide (n ≤ t) && x.toBitVec.getLsbD (t - n)) := by
  have h : n % 18446744073709551616 % 64 = n := by omega
  by_cases hnt : n ≤ t
  · simp [h, ht, hnt, Nat.not_lt.2 hnt, BitVec.getLsbD_eq_getElem (show t - n < 64 by omega)]
  · simp [h, ht, hnt, Nat.lt_of_not_le hnt]

/-- Widening a byte to a lane keeps its bits. -/
theorem u8_bit (b : UInt8) (t : ℕ) (ht : t < 64) :
    b.toUInt64.toBitVec.getLsbD t = b.toBitVec.getLsbD t := by
  simp [ht]

/-- A byte shifted to position `k` of a lane has its bits there and zeros elsewhere. -/
theorem byte_shl_bit (b : UInt8) (k t : ℕ) (hk : k < 8) (ht : t < 64) :
    (b.toUInt64 <<< (8 * k).toUInt64).toBitVec.getLsbD t =
      (decide (k = t / 8) && b.toBitVec.getLsbD (t % 8)) := by
  rw [shl_bit _ _ _ (by omega) ht, u8_bit _ _ (by omega)]
  by_cases h : k = t / 8
  · have : t - 8 * k = t % 8 := by omega
    simp [h, show 8 * (t / 8) ≤ t by omega]
    rw [← h, this]
  · by_cases h2 : 8 * k ≤ t
    · have : 8 ≤ t - 8 * k := by omega
      simp [h, BitVec.getLsbD_of_ge _ _ this]
    · simp [h, h2]

/-- Bit `t` of lane `i` of a block is bit `t % 8` of its byte `8 * i + t / 8`. -/
theorem littleEndianLane_bit (l : Bytes) (i t : ℕ) (ht : t < 64) :
    (littleEndianLane l i).toBitVec.getLsbD t =
      (l.getD (8 * i + t / 8) 0).toBitVec.getLsbD (t % 8) := by
  have key : ∀ n ≤ 8, ((List.range n).foldl (fun acc k ↦ acc |||
      ((l.getD (8 * i + k) 0).toUInt64 <<< (8 * k).toUInt64)) (0 : UInt64)).toBitVec.getLsbD t =
      (decide (t / 8 < n) && (l.getD (8 * i + t / 8) 0).toBitVec.getLsbD (t % 8)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or,
        BitVec.getLsbD_or, ih (by omega), byte_shl_bit _ _ _ (by omega) ht]
      by_cases h : n = t / 8
      · subst h; simp
      · have : t / 8 < n + 1 ↔ t / 8 < n := by omega
        simp [h, this]
  have := key 8 le_rfl
  rwa [decide_eq_true (by omega : t / 8 < 8), Bool.true_and] at this

/-- Lanes with the same 64 bits are equal. -/
theorem uint64_ext {x y : UInt64}
    (h : ∀ t < 64, x.toBitVec.getLsbD t = y.toBitVec.getLsbD t) : x = y :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun t ht ↦ h t ht)

/-! ### Absorbing a byte -/

/-- `lane` reads the state's entry. -/
theorem lane_eq (s : KeccakState) (i : ℕ) (h : i < 25) : lane s i = s[i] := by
  simp [lane, h]

/-- The state with byte `b` XORed into its byte `j`. -/
def xorByte (s : KeccakState) (j : ℕ) (b : UInt8) : KeccakState :=
  Vector.ofFn fun i ↦
    if i.val = j / 8 then lane s i ^^^ (b.toUInt64 <<< (8 * (j % 8)).toUInt64) else lane s i

/-- The state with the block `l` XORed into its rate. -/
def xorBlock (s : KeccakState) (l : Bytes) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17 then lane s i ^^^ littleEndianLane l i else lane s i

/-- XORing one more byte into a block that is XORed into the state. -/
theorem xorByte_xorBlock (s : KeccakState) (l l' : Bytes) (j : ℕ) (b : UInt8) (hj : j < 136)
    (h : ∀ k < 136, l'.getD k 0 = if k = j then l.getD k 0 ^^^ b else l.getD k 0) :
    xorByte (xorBlock s l) j b = xorBlock s l' := by
  refine Vector.ext fun i hi ↦ ?_
  simp only [xorByte, xorBlock, Vector.getElem_ofFn, lane_eq _ i hi]
  by_cases h17 : i < 17
  · simp only [h17, ite_true]
    have key : ∀ t < 64, (littleEndianLane l' i).toBitVec.getLsbD t =
        ((littleEndianLane l i).toBitVec.getLsbD t ^^
          (decide (i = j / 8) && (decide (j % 8 = t / 8) && b.toBitVec.getLsbD (t % 8)))) := by
      intro t ht
      rw [littleEndianLane_bit _ _ _ ht, littleEndianLane_bit _ _ _ ht, h _ (by omega)]
      by_cases hk : 8 * i + t / 8 = j
      · have h1 : i = j / 8 := by omega
        have h2 : j % 8 = t / 8 := by omega
        rw [ite_eq_left hk, decide_eq_true h1, decide_eq_true h2]
        simp only [UInt8.toBitVec_xor, BitVec.getLsbD_xor, Bool.true_and]
      · rw [ite_eq_right hk]
        have : ¬ (i = j / 8 ∧ j % 8 = t / 8) := by omega
        by_cases h1 : i = j / 8
        · have h2 : ¬ j % 8 = t / 8 := fun h2 ↦ this ⟨h1, h2⟩
          rw [decide_eq_false h2]; simp
        · rw [decide_eq_false h1]; simp
    refine uint64_ext fun t ht ↦ ?_
    split_ifs with hij
    · rw [UInt64.toBitVec_xor, UInt64.toBitVec_xor, UInt64.toBitVec_xor, BitVec.getLsbD_xor,
        BitVec.getLsbD_xor, BitVec.getLsbD_xor, key t ht, byte_shl_bit _ _ _ (by omega) ht,
        decide_eq_true hij, Bool.true_and, Bool.xor_assoc]
    · rw [UInt64.toBitVec_xor, UInt64.toBitVec_xor, BitVec.getLsbD_xor,
        BitVec.getLsbD_xor, key t ht, decide_eq_false hij, Bool.false_and, Bool.xor_false]
  · have : ¬ i = j / 8 := by omega
    simp [h17, this]

/-- XORing an empty block changes nothing. -/
theorem xorBlock_nil (s : KeccakState) : xorBlock s [] = s := by
  refine Vector.ext fun i hi ↦ ?_
  have : littleEndianLane [] i = 0 := by
    refine uint64_ext fun t ht ↦ ?_
    rw [littleEndianLane_bit _ _ _ ht]; simp
  simp [xorBlock, this, lane_eq _ i hi]

/-- The sponge after one more byte: the state, and the number of bytes in its current block. -/
def absorbByte (s : KeccakState × ℕ) (b : UInt8) : KeccakState × ℕ :=
  if s.2 + 1 = 136 then (keccakF1600 (xorByte s.1 s.2 b), 0) else (xorByte s.1 s.2 b, s.2 + 1)

/-- Appending `b` to `l` is XORing it into the zero that follows `l`. -/
theorem getD_snoc (l : Bytes) (b : UInt8) (k : ℕ) :
    (l ++ [b]).getD k 0 = if k = l.length then l.getD k 0 ^^^ b else l.getD k 0 := by
  split_ifs with hk
  · subst hk; simp
  · rcases Nat.lt_or_gt_of_ne hk with hk | hk
    · rw [List.getD_append _ _ _ _ hk]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

/-- Fewer bytes than a block are XORed into the state. -/
theorem foldl_absorbByte_lt (s : KeccakState) (l : Bytes) (h : l.length < 136) :
    l.foldl absorbByte (s, 0) = (xorBlock s l, l.length) := by
  induction l using List.reverseRecOn with
  | nil => simp [xorBlock_nil]
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton] at h
    rw [List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil, absorbByte,
      ite_eq_right (by simp only; omega), List.length_append, List.length_singleton,
      xorByte_xorBlock s l (l ++ [b]) l.length b (by omega) fun k _ ↦ getD_snoc l b k]

/-- A whole block is XORed into the state, which is then permuted. -/
theorem foldl_absorbByte_eq (s : KeccakState) (l : Bytes) (h : l.length = 136) :
    l.foldl absorbByte (s, 0) = (keccakF1600 (xorBlock s l), 0) := by
  obtain rfl | ⟨l, b, rfl⟩ := l.eq_nil_or_concat'
  · simp at h
  · rw [List.length_append, List.length_singleton] at h
    rw [List.foldl_append, foldl_absorbByte_lt s l (by omega), List.foldl_cons, List.foldl_nil,
      absorbByte, ite_eq_left (by simp only; omega),
      xorByte_xorBlock s l (l ++ [b]) l.length b (by omega) fun k _ ↦ getD_snoc l b k]

/-- XORing the two padding bytes is XORing the specification's padded block. -/
theorem xorByte_pad (s : KeccakState) (l : Bytes) (first : UInt8) (h : l.length < 136) :
    xorByte (xorByte (xorBlock s l) l.length first) 135 0x80 = xorBlock s (padBlock first l) := by
  have h0 : ∀ k, (l ++ List.replicate (rate - l.length) (0 : UInt8)).getD k 0 = l.getD k 0 := by
    intro k
    rcases Nat.lt_or_ge k l.length with hk | hk
    · rw [List.getD_append _ _ _ _ hk]
    · rw [List.getD_append_right _ _ _ _ hk, List.getD_eq_default l _ hk]
      simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl
  have hm : ∀ (x : Bytes) (n k : ℕ) (b : UInt8), x.length = 136 → k < 136 →
      (x.modify n (· ^^^ b)).getD k 0 = if k = n then x.getD k 0 ^^^ b else x.getD k 0 := by
    intro x n k b hx hk
    rw [List.getD_eq_getElem _ _ (by simpa [hx] using hk), List.getD_eq_getElem _ _ (by omega),
      List.getElem_modify]
    by_cases hkn : k = n
    · simp [hkn]
    · simp [hkn, Ne.symm hkn]
  have hl : (l ++ List.replicate (rate - l.length) (0 : UInt8)).length = 136 := by
    simp [rate]; omega
  rw [xorByte_xorBlock s l _ l.length first h fun k hk ↦ by rw [hm _ _ _ _ hl hk, h0],
    xorByte_xorBlock s _ (padBlock first l) 135 0x80 (by omega) fun k hk ↦ ?_]
  exact hm _ _ _ _ (by simpa using hl) hk

/-- Absorbing byte by byte and then padding is the specification's absorption. -/
theorem absorb_pad (first : UInt8) (n : ℕ) : ∀ (s : KeccakState) (d : Bytes), d.length / 136 = n →
    keccakF1600 (xorByte (xorByte (d.foldl absorbByte (s, 0)).1 (d.foldl absorbByte (s, 0)).2 first)
      135 0x80) = run (absorbWith queryPermutation first n s d) := by
  induction n with
  | zero =>
    intro s d hd
    rw [foldl_absorbByte_lt s d (by omega), absorbWith, absorbBlockWith, run_query]
    exact congrArg _ (xorByte_pad s d first (by omega))
  | succ n ih =>
    intro s d hd
    have ht : (d.take 136).length = 136 := by simp; omega
    have hf : d.foldl absorbByte (s, 0) =
        (d.drop 136).foldl absorbByte (keccakF1600 (xorBlock s (d.take 136)), 0) := by
      conv_lhs => rw [← List.take_append_drop 136 d, List.foldl_append, foldl_absorbByte_eq s _ ht]
    rw [hf, ih _ _ (by simp; omega), absorbWith, run_bind, absorbBlockWith, run_query]
    rfl

/-! ### Squeezing a byte -/

/-- Byte `j` of a state. -/
def stateByte (s : KeccakState) (j : ℕ) : UInt8 :=
  (lane s (j / 8) >>> (8 * (j % 8)).toUInt64).toUInt8

/-- Byte `j` of the output squeezed from `s`. -/
def outByte (s : KeccakState) (j : ℕ) : UInt8 := stateByte (keccakF1600^[j / 136] s) (j % 136)

/-- The specification's `rateBytes` lists the bytes `stateByte`. -/
theorem rateBytes_getD (s : KeccakState) (j : ℕ) (h : j < 136) :
    (rateBytes s).toList.getD j 0 = stateByte s j := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp [rateBytes, wordBytes, stateByte, List.getElem?_range (show j % 8 < 8 by omega)]

/-- The specification's squeezed blocks hold the bytes `outByte`. -/
theorem squeezeWith_getD (n : ℕ) : ∀ (s : KeccakState) (j : ℕ), j < 136 * (n + 1) →
    ((run (squeezeWith queryPermutation n s)).flatMap Vector.toList).getD j 0 = outByte s j := by
  induction n with
  | zero =>
    intro s j hj
    have h1 : j / 136 = 0 := by omega
    have h2 : j % 136 = j := by omega
    rw [squeezeWith, run_pure, outByte, h1, h2, List.flatMap_singleton,
      rateBytes_getD s j (by omega)]
    rfl
  | succ n ih =>
    intro s j hj
    rw [squeezeWith, run_bind, run_bind, run_pure, run_query, List.flatMap_cons]
    rcases Nat.lt_or_ge j 136 with h | h
    · have h1 : j / 136 = 0 := by omega
      have h2 : j % 136 = j := by omega
      rw [List.getD_append _ _ _ _ (by simpa using h), rateBytes_getD s j h, outByte, h1, h2]
      rfl
    · have h1 : j / 136 = (j - 136) / 136 + 1 := by omega
      have h2 : j % 136 = (j - 136) % 136 := by omega
      rw [List.getD_append_right _ _ _ _ (by simpa using h), Vector.length_toList,
        ih _ _ (by omega), outByte, outByte, h1, h2, Function.iterate_succ_apply]

/-- The specification's SHAKE256 is the first `L` bytes squeezed. -/
theorem run_shake256 (d : Bytes) (L : ℕ) : run (Spec.shake256 d L) = (List.range L).map
    (outByte (run (absorbWith queryPermutation 0x1f (d.length / 136) (Vector.replicate 25 0) d))) := by
  rw [Spec.shake256, run_map, shake256With, run_bind, run_bind, run_pure]
  refine List.ext_getElem (by simp) fun j h _ ↦ ?_
  have hj : j < L := by simpa using h
  rw [Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact squeezeWith_getD _ _ _ (by simp only [rate]; omega)

/-- The specification's Keccak-256 is the first 32 bytes squeezed. -/
theorem run_keccak256 (d : Bytes) : run (Spec.keccak256 d) = (List.range 32).map
    (outByte (run (absorbWith queryPermutation 0x01 (d.length / 136) (Vector.replicate 25 0) d))) := by
  rw [Spec.keccak256, run_map, keccak256With, run_bind, run_pure]
  rfl

end libxmss.Proofs.Hash
