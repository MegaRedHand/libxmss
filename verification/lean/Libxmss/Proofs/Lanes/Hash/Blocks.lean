import Libxmss.Proofs.Lanes.Hash.Values

/-! # A padded block in a state, lane by lane -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Model leanXMSS.Keccak libxmss.Proofs.Hash

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-! ### The specification's hash as a value in words -/

/-- The specification's sponge after absorbing `d`. -/
def absorbed (first : UInt8) (d : Bytes) : KeccakState :=
  run (absorbWith queryPermutation first (d.length / 136) (Vector.replicate 25 0) d)

/-- The first 20 bytes of a Keccak-256 digest are a value: two lanes and half a lane. -/
theorem keccak_value (d : Bytes) :
    (run (Spec.keccak256 d)).take 20 = valueBytes (lane (absorbed 0x01 d) 0)
        (lane (absorbed 0x01 d) 1)
        (lane (absorbed 0x01 d) 2 <<< (32 : ℕ).toUInt64 >>> (32 : ℕ).toUInt64) ∧
      (lane (absorbed 0x01 d) 2 <<< (32 : ℕ).toUInt64 >>> (32 : ℕ).toUInt64).toNat < 2 ^ 32 := by
  have h : run (Spec.keccak256 d) = digestBytes #v[lane (absorbed 0x01 d) 0,
      lane (absorbed 0x01 d) 1, lane (absorbed 0x01 d) 2, lane (absorbed 0x01 d) 3] := by
    rw [Spec.keccak256, run_map, keccak256With, run_bind, run_pure]
    rfl
  rw [h]
  generalize lane (absorbed 0x01 d) 0 = x
  generalize lane (absorbed 0x01 d) 1 = y
  generalize lane (absorbed 0x01 d) 2 = z
  generalize lane (absorbed 0x01 d) 3 = w
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := exists_pack x
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩ := exists_pack y
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, rfl⟩ := exists_pack z
  rw [pack_shl32, pack_shr32]
  rw [show digestBytes #v[pack b0 b1 b2 b3 b4 b5 b6 b7, pack c0 c1 c2 c3 c4 c5 c6 c7,
    pack d0 d1 d2 d3 d4 d5 d6 d7, w] = wordBytes (pack b0 b1 b2 b3 b4 b5 b6 b7) ++
      (wordBytes (pack c0 c1 c2 c3 c4 c5 c6 c7) ++ (wordBytes (pack d0 d1 d2 d3 d4 d5 d6 d7) ++
        (wordBytes w ++ []))) from rfl, pack_wordBytes, pack_wordBytes, pack_wordBytes]
  exact value_pack ..

/-! ### One block -/

/-- The state's words that hold the last block `d` of a message, padded, and nothing else. -/
def blockWords (first : UInt8) (d : Bytes) : List UInt64 :=
  (List.range 17).map (littleEndianLane (padBlock first d)) ++ List.replicate 8 0

private theorem modify_append {α : Type} (a b : List α) (x : α) (f : α → α) :
    (a ++ x :: b).modify a.length f = a ++ f x :: b := by
  induction a with
  | nil => rfl
  | cons y a ih => simpa using ih

/-- The padding of a last block of less than 135 bytes. -/
theorem padBlock_eq (first : UInt8) (d : Bytes) (h : d.length < 135) :
    padBlock first d = d ++ first :: (List.replicate (134 - d.length) 0 ++ [0x80]) := by
  obtain ⟨n, hn⟩ : ∃ n, 134 - d.length = n := ⟨_, rfl⟩
  have e : ∀ m, List.replicate (m + 1) (0 : UInt8) = List.replicate m 0 ++ [0] := fun m ↦
    List.replicate_succ'
  rw [padBlock, rate, show 136 - d.length = n + 1 + 1 by omega, hn, List.replicate_succ,
    modify_append, e, UInt8.zero_xor]
  have := modify_append (d ++ first :: List.replicate n 0) [] 0 (· ^^^ padLast)
  rw [show (d ++ first :: List.replicate n 0).length = 136 - 1 by simp; omega] at this
  simpa [padLast] using this

/-- The words of a last block, each by its bytes. -/
theorem blockWords_eq (first : UInt8) (d : Bytes) (h : d.length < 135) : blockWords first d =
    (List.range 17).map (fun i ↦
      let l := d ++ first :: (List.replicate (134 - d.length) 0 ++ [0x80])
      pack (l.getD (8 * i) 0) (l.getD (8 * i + 1) 0) (l.getD (8 * i + 2) 0) (l.getD (8 * i + 3) 0)
        (l.getD (8 * i + 4) 0) (l.getD (8 * i + 5) 0) (l.getD (8 * i + 6) 0)
        (l.getD (8 * i + 7) 0)) ++ List.replicate 8 (pack 0 0 0 0 0 0 0 0) := by
  rw [← padBlock_eq _ _ h, blockWords, show pack 0 0 0 0 0 0 0 0 = 0 by decide]
  rfl

/-- A state that holds a padded message of less than a block is, once permuted, the absorbed
message. -/
theorem absorbed_block (a : Array S 25#usize) (k : ℕ) (first : UInt8) (d : Bytes)
    (hd : d.length < 136) (h : a.val.map (K.lane · k) = blockWords first d) :
    keccakF1600 (Vector.ofFn fun i : Fin 25 ↦ K.lane a.val[i.val]! k) = absorbed first d := by
  rw [absorbed, Nat.div_eq_of_lt hd, absorbWith, absorbBlockWith, run_query]
  refine congrArg _ (Vector.ext fun i hi ↦ ?_)
  have hl : i < a.val.length := by simpa using hi
  have e : (a.val.map (K.lane · k))[i]'(by simpa using hl) = K.lane a.val[i]! k := by
    rw [List.getElem_map, getElem!_pos a.val i hl]
  rw [Vector.getElem_ofFn, Vector.getElem_ofFn, ← e]
  simp only [h, blockWords, List.getElem_append, List.length_map, List.length_range]
  have z : lane (Vector.replicate 25 0) i = 0 := by rw [lane_eq _ _ hi, Vector.getElem_replicate]
  split_ifs with h17
  · simp [z]
  · rw [List.getElem_replicate, z]

/-! ### Constants -/

theorem LAST_eq : lanes.LAST = ok 0x8000000000000000#u64 := by
  rw [lanes.LAST]; rfl

theorem word_zero : word 0#u64 = pack 0 0 0 0 0 0 0 0 := by decide

theorem word_last : word 0x8000000000000000#u64 = pack 0 0 0 0 0 0 0 0x80 := by decide

/-! ### Rust's shifts -/

theorem word_shl (x : Std.U64) (y : Std.I32) (n : ℕ) (hy : y.val = n) (hn : n < 64) :
    x <<< y ⦃ z => word z = word x <<< n.toUInt64 ⦄ := by
  refine WP.spec_mono (U64.ShiftLeft_IScalar_spec x y (by omega) (by omega)) fun z hz ↦ ?_
  have hy : y.toNat = n := by simp [hy]
  rw [show word z = ⟨x.bv <<< y.toNat⟩ from congrArg UInt64.ofBitVec hz.2, hy,
    shiftLeft_eq _ _ hn, word]

theorem word_shr (x : Std.U64) (y : Std.I32) (n : ℕ) (hy : y.val = n) (hn : n < 64) :
    x >>> y ⦃ z => word z = word x >>> n.toUInt64 ⦄ := by
  refine WP.spec_mono (U64.ShiftRight_IScalar_spec x y (by omega) (by omega)) fun z hz ↦ ?_
  have hy : y.toNat = n := by simp [hy]
  rw [show word z = ⟨x.bv >>> y.toNat⟩ from congrArg UInt64.ofBitVec hz.2, hy,
    shiftRight_eq _ _ hn, word]

/-- A byte as a word. -/
theorem byte_pack (b : UInt8) : b.toUInt64 = pack b 0 0 0 0 0 0 0 := by
  refine uint64_ext fun t ht ↦ ?_
  rw [u8_bit _ _ ht, show pack b 0 0 0 0 0 0 0 = packF ([b, 0, 0, 0, 0, 0, 0, 0].getD · 0) from rfl,
    packF_bit _ t ht]
  by_cases h : t < 8
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]; rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    have h1 : t / 8 < 8 := by omega
    have h2 : 1 ≤ t / 8 := by omega
    generalize t / 8 = q at *
    interval_cases q <;> exact (BitVec.getLsbD_zero ..).symm

/-- One in byte `n` of a word. -/
theorem one_shl (y : Std.I32) (n : ℕ) (hy : y.val = 8 * n) (hn : n < 8) :
    1#u64 <<< y ⦃ c => word c = packF fun k ↦ if k = n then 1 else 0 ⦄ := by
  refine WP.spec_mono (word_shl _ y (8 * n) (by simpa using hy) (by omega)) fun c hc ↦ ?_
  rw [hc, show word 1#u64 = packF ([1, 0, 0, 0, 0, 0, 0, 0].getD · 0) by decide, packF_shl _ n hn]
  clear hc hy
  interval_cases n <;> rfl

/-! ### The parameter and an address -/

/-- `prefix` returns the words of `p` and of an address. -/
theorem prefix.spec (p : Array S 3#usize) (kind : Std.U8) (e : S) (w : Std.U32) (j : S) :
    lanes.prefix L p kind e w j ⦃ r => ∀ k < K.width,
      K.lane r.val[0]! k = K.lane p.val[0]! k ∧ K.lane r.val[1]! k = K.lane p.val[1]! k ∧
      K.lane r.val[2]! k = K.lane p.val[2]! k ∧
      K.lane r.val[3]! k = pack 0 0 0 0 0 (byte kind) 0 0 ^^^ K.lane e k <<< (48 : ℕ).toUInt64 ∧
      K.lane r.val[4]! k = K.lane e k >>> (16 : ℕ).toUInt64 ^^^
        field w.val <<< (16 : ℕ).toUInt64 ^^^ K.lane j k <<< (48 : ℕ).toUInt64 ∧
      K.lane r.val[5]! k = K.lane j k >>> (16 : ℕ).toUInt64 ⦄ := by
  unfold lanes.prefix
  simp (disch := simp) only [lift, bind_ok, index_eq]
  refine WP.spec_bind (Pₘ := fun x ↦ word x = pack 0 0 0 0 0 (byte kind) 0 0) ?_ fun x hx ↦ ?_
  · refine WP.spec_mono (word_shl _ _ 40 (by simp) (by decide)) fun x hx ↦ ?_
    rw [hx, byte_toUInt64, byte_pack]
    exact packF_shl ([byte kind, 0, 0, 0, 0, 0, 0, 0].getD · 0) 5 (by decide)
  refine WP.spec_bind (K.splat _) fun t3 h3 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t4 h4 ↦ ?_
  refine WP.spec_bind (K.xor _ _) fun t5 h5 ↦ ?_
  refine WP.spec_bind (K.shr _ _ (by simp)) fun t6 h6 ↦ ?_
  refine WP.spec_bind (swap.spec _) fun s hs ↦ ?_
  refine WP.spec_bind (Pₘ := fun y ↦ word y = field w.val <<< (16 : ℕ).toUInt64) ?_ fun y hy ↦ ?_
  · exact WP.spec_mono (word_shl _ _ 16 (by simp) (by decide)) fun y hy ↦ by rw [hy, hs]
  refine WP.spec_bind (K.splat _) fun t7 h7 ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by simp)) fun t8 h8 ↦ ?_
  refine WP.spec_bind (K.xor3 _ _ _) fun t9 h9 ↦ ?_
  refine WP.spec_bind (K.shr _ _ (by simp)) fun t10 h10 ↦ ?_
  rw [WP.spec_ok]
  refine fun k hk ↦ ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change K.lane t5 k = _
    rw [h5 k hk, h3 k hk, h4 k hk, hx]; rfl
  · change K.lane t9 k = _
    rw [h9 k hk, h6 k hk, h7 k hk, h8 k hk, hy]; rfl
  · change K.lane t10 k = _
    rw [h10 k hk]; rfl

end libxmss.Proofs
