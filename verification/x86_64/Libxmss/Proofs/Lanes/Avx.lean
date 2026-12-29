import Libxmss.Proofs.Lanes.Scalar

/-! # The AVX2 and AVX-512 kernels are lawful, by the models in `Code/FunsExternal.lean` -/

-- Intel's type names start with underscores, which Lean takes for internal names.
set_option linter.internalConstructors false

open Aeneas Aeneas.Std Result
open leanXMSS

namespace libxmss.Proofs

/-! ### One lane of an instruction -/

theorem word_unsigned (x : Std.U64) : word (unsigned (UScalar.hcast .I64 x)) = word x := by
  apply UInt64.eq_of_toBitVec_eq
  change (UScalar.hcast .I64 x).bv = x.bv
  rw [UScalar.hcast_bv_eq]
  exact BitVec.setWidth_eq _

theorem word_hcast (x : Std.U64) :
    word (IScalar.hcast .U64 (⟨x.bv⟩ : Std.I64)) = word x := by
  apply UInt64.eq_of_toBitVec_eq
  change (IScalar.hcast .U64 (⟨x.bv⟩ : Std.I64)).bv = x.bv
  rw [IScalar.hcast_bv_eq]
  exact BitVec.signExtend_eq _

section Lanes
variable {m : ℕ} (a b c : Fin m → Std.U64) (k : Fin m)

theorem word_sll (n : ℕ) (h : n < 64) :
    word (ofLanes64 (Lanes64.sll (toLanes64 a) n) k) = word (a k) <<< n.toUInt64 :=
  (congrArg UInt64.ofBitVec (ite_eq_left h)).trans (ofBitVec_shl (a k).bv n h)

theorem word_srl (n : ℕ) (h : n < 64) :
    word (ofLanes64 (Lanes64.srl (toLanes64 a) n) k) = word (a k) >>> n.toUInt64 :=
  (congrArg UInt64.ofBitVec (ite_eq_left h)).trans (ofBitVec_shr (a k).bv n h)

/-- The shift count goes through a signed number and a vector register. -/
theorem count_val (n : Std.U32) :
    (toLanes64 (ofLanes64 (Lanes64.movd (UScalar.hcast .I32 n).bv)) 0).toNat = n.val := by
  change ((UScalar.hcast .I32 n).bv.setWidth 64).toNat = n.bv.toNat
  rw [UScalar.hcast_bv_eq]
  have := n.bv.isLt
  simp only [BitVec.toNat_setWidth]
  simp at this ⊢
  omega

theorem imm8_eq (r : Std.I32) (n : ℕ) (hr : r.val = n) (h : n < 256) : Lanes64.imm8 r.bv = n := by
  have : r.bv.toNat = n := by
    have h1 : r.bv.toInt = n := hr
    have h2 := r.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h1
    simp at h1 h2
    split_ifs at h1 <;> omega
  refine (BitVec.toNat_setWidth 8 r.bv).trans ?_
  rw [this]
  omega

/-- A rotation as two shifts. -/
theorem word_shifts (n : ℕ) (h0 : 0 < n) (h : n < 64) :
    word (ofLanes64 (Lanes64.or (Lanes64.sll (toLanes64 a) n)
      (Lanes64.srl (toLanes64 a) (64 - n))) k)
      = Keccak.rot (word (a k)) n := by
  refine (congrArg₂ (· ||| ·) (word_sll a k n h) (word_srl a k (64 - n) (by omega))).trans ?_
  rw [Keccak.rot, ite_eq_right (by omega)]

theorem add_xor_shift (b : BitVec 64) : (b + b) ^^^ (b >>> 63) = b.rotateLeft 1 := by
  have h : b + b = b <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]
    omega
  rw [h, BitVec.rotateLeft_def]
  ext i hi
  rcases i with _ | i
  · simp
  · simp [BitVec.getLsbD_of_ge b (63 + (i + 1)) (by omega)]

theorem word_double :
    word (ofLanes64 (Lanes64.xor
      (Lanes64.xor (toLanes64 a) (Lanes64.add (toLanes64 b) (toLanes64 b)))
      (Lanes64.srl (toLanes64 b) 63)) k) = word (a k) ^^^ Keccak.rot (word (b k)) 1 := by
  refine Eq.trans ?_ (congrArg (word (a k) ^^^ ·) (rotateLeft_eq (b k).bv 1 (by decide)))
  apply UInt64.eq_of_toBitVec_eq
  change (a k).bv ^^^ ((b k).bv + (b k).bv) ^^^ ((b k).bv >>> 63) =
    (a k).bv ^^^ (b k).bv.rotateLeft 1
  rw [BitVec.xor_assoc]
  exact congrArg _ (add_xor_shift (b k).bv)

theorem ofBits_eq (f : Fin 64 → Bool) (r : BitVec 64)
    (h : ∀ i (hi : i < 64), f ⟨i, hi⟩ = r.getLsbD i) : Lanes64.ofBits f = r :=
  BitVec.eq_of_getLsbD_eq fun i hi ↦
    (BitVec.iunfoldr_getLsbD (fun _ ↦ ()) ⟨i, hi⟩ fun _ ↦ rfl).trans (h i hi)

/-- VPTERNLOGQ computes `g` at every bit if its table is the table of `g`. -/
theorem ternary_eq (table : ℕ) (g : Bool → Bool → Bool → Bool) (a b c : Lanes64.Reg m)
    (h : ∀ x y z : Bool, table.testBit (4 * x.toNat + 2 * y.toNat + z.toNat) = g x y z) :
    Lanes64.ternary table a b c k = Lanes64.ofBits fun i ↦
      g ((a k).getLsbD i) ((b k).getLsbD i) ((c k).getLsbD i) := by
  unfold Lanes64.ternary
  simp only [h]

theorem word_ternary_xor :
    word (ofLanes64 (Lanes64.ternary 0x96 (toLanes64 a) (toLanes64 b) (toLanes64 c)) k) =
      word (a k) ^^^ word (b k) ^^^ word (c k) := by
  refine congrArg UInt64.ofBitVec (a₂ := (a k).bv ^^^ (b k).bv ^^^ (c k).bv) ?_
  change Lanes64.ternary 0x96 _ _ _ k = _
  rw [ternary_eq k 0x96 (fun x y z ↦ (x ^^ y) ^^ z) _ _ _ (by decide)]
  exact ofBits_eq _ _ fun i _ ↦ by simp [toLanes64]

theorem word_ternary_chi :
    word (ofLanes64 (Lanes64.ternary 0xd2 (toLanes64 a) (toLanes64 b) (toLanes64 c)) k) =
      word (a k) ^^^ (~~~word (b k) &&& word (c k)) := by
  refine congrArg UInt64.ofBitVec (a₂ := (a k).bv ^^^ (~~~(b k).bv &&& (c k).bv)) ?_
  change Lanes64.ternary 0xd2 _ _ _ k = _
  rw [ternary_eq k 0xd2 (fun x y z ↦ x ^^ (!y && z)) _ _ _ (by decide)]
  exact ofBits_eq _ _ fun i hi ↦ by simp [toLanes64, hi]

end Lanes

/-! ### Reading a slice -/

theorem index_at {β : Type} (x : Slice Std.U64) (i : Std.Usize) (h : i.val < x.val.length)
    (f : Std.U64 → Result β) :
    Std.bind (Slice.index_usize x i) f = f (x.val[i.val + 0]!) := by
  simp [Slice.index_usize, h]

/-- The lane `at + c` of a slice. -/
theorem index_add {β : Type} (x : Slice Std.U64) (i c : Std.Usize)
    (h : i.val + c.val < x.val.length) (f : Std.U64 → Result β) :
    Std.bind (i + c) (fun j ↦ Std.bind (Slice.index_usize x j) f) = f (x.val[i.val + c.val]!) := by
  obtain ⟨j, hj, hv⟩ : ∃ j, i + c = ok j ∧ j.val = i.val + c.val := by
    have := UScalar.add_spec (x := i) (y := c) (by have := x.property; scalar_tac)
    revert this
    cases i + c <;> simp
  rw [hj, bind_ok, ← hv, index_at x j (by omega), Nat.add_zero]

open _root_.core.core_arch libxmss.core.core_arch.x86 in
/-- The AVX2 kernel. -/
def avx2Lawful : Lawful __m256i.Insts.LibxmssKernelsLane where
  width := 4
  width_dvd := by decide
  WIDTH := by simp [__m256i.Insts.LibxmssKernelsLane.WIDTH]
  HOLDS_A_STATE := ⟨_, rfl⟩
  lane r k := word (r.lane (Fin.ofNat 4 k))
  splat x := by
    simp only [__m256i.Insts.LibxmssKernelsLane.splat, lift, bind_ok,
      x86.avx._mm256_set1_epi64x, WP.spec_ok]
    exact fun _ _ ↦ word_unsigned x
  load x i h := by
    have h : i.val + 4 ≤ x.val.length := h
    simp only [__m256i.Insts.LibxmssKernelsLane.load, lift, bind_ok]
    rw [index_add x i 3#usize (by simp; omega), index_add x i 2#usize (by simp; omega),
      index_add x i 1#usize (by simp; omega), index_at x i (by omega)]
    simp only [x86.avx._mm256_set_epi64x, WP.spec_ok]
    intro k hk
    interval_cases k <;> exact word_unsigned _
  get a k h := by
    have h : k.val < 4 := h
    simp only [__m256i.Insts.LibxmssKernelsLane.get, x86_64.avx._mm256_extract_epi64]
    generalize k.val = k at h
    interval_cases k <;> simp only [bind_ok, WP.spec_ok] <;> exact word_hcast _
  shl a n h := by
    simp only [__m256i.Insts.LibxmssKernelsLane.shl, lift, bind_ok, x86.sse2._mm_cvtsi32_si128,
      x86.avx2._mm256_sll_epi64, WP.spec_ok]
    intro k _
    refine Eq.trans ?_ (word_sll a.lane _ _ h)
    exact congrArg (fun m ↦ word (ofLanes64 (Lanes64.sll _ m) _)) (count_val n)
  shr a n h := by
    simp only [__m256i.Insts.LibxmssKernelsLane.shr, lift, bind_ok, x86.sse2._mm_cvtsi32_si128,
      x86.avx2._mm256_srl_epi64, WP.spec_ok]
    intro k _
    refine Eq.trans ?_ (word_srl a.lane _ _ h)
    exact congrArg (fun m ↦ word (ofLanes64 (Lanes64.srl _ m) _)) (count_val n)
  xor a b := (WP.spec_ok _).2 fun _ _ ↦ rfl
  xor3 a b c := by
    simp only [__m256i.Insts.LibxmssKernelsLane.xor3, __m256i.Insts.LibxmssKernelsLane.xor,
      x86.avx2._mm256_xor_si256, bind_ok, WP.spec_ok]
    exact fun _ _ ↦ rfl
  xor_rotated a b := by
    simp only [__m256i.Insts.LibxmssKernelsLane.xor_rotated,
      __m256i.Insts.LibxmssKernelsLane.xor3, __m256i.Insts.LibxmssKernelsLane.xor,
      x86.avx2._mm256_xor_si256, x86.avx2._mm256_add_epi64, x86.avx2._mm256_srli_epi64,
      bind_ok, WP.spec_ok, imm8_eq 63#i32 63 rfl (by decide)]
    exact fun _ _ ↦ word_double a.lane b.lane _
  xor_rotate l r n hl hr h0 h a b := by
    simp only [__m256i.Insts.LibxmssKernelsLane.xor_rotate, __m256i.Insts.LibxmssKernelsLane.xor,
      x86.avx2._mm256_xor_si256, x86.avx2._mm256_slli_epi64, x86.avx2._mm256_srli_epi64,
      x86.avx2._mm256_or_si256, bind_ok, WP.spec_ok, imm8_eq l n hl (by omega),
      imm8_eq r (64 - n) (by omega) (by omega)]
    exact fun _ _ ↦ word_shifts (fun k ↦ a.lane k ^^^ b.lane k) _ n h0 h
  chi a b c := by
    simp only [__m256i.Insts.LibxmssKernelsLane.chi, __m256i.Insts.LibxmssKernelsLane.xor,
      x86.avx2._mm256_xor_si256, x86.avx2._mm256_andnot_si256, bind_ok, WP.spec_ok]
    exact fun _ _ ↦ rfl

open _root_.core.core_arch libxmss.core.core_arch.x86 in
/-- The AVX-512 kernel. -/
def avx512Lawful : Lawful __m512i.Insts.LibxmssKernelsLane where
  width := 8
  width_dvd := by decide
  WIDTH := by simp [__m512i.Insts.LibxmssKernelsLane.WIDTH]
  HOLDS_A_STATE := ⟨_, rfl⟩
  lane r k := word (r.lane (Fin.ofNat 8 k))
  splat x := by
    simp only [__m512i.Insts.LibxmssKernelsLane.splat, lift, bind_ok,
      x86.avx512f._mm512_set1_epi64, WP.spec_ok]
    exact fun _ _ ↦ word_unsigned x
  load x i h := by
    have h : i.val + 8 ≤ x.val.length := h
    simp only [__m512i.Insts.LibxmssKernelsLane.load, lift, bind_ok]
    rw [index_add x i 7#usize (by simp; omega), index_add x i 6#usize (by simp; omega),
      index_add x i 5#usize (by simp; omega), index_add x i 4#usize (by simp; omega),
      index_add x i 3#usize (by simp; omega), index_add x i 2#usize (by simp; omega),
      index_add x i 1#usize (by simp; omega), index_at x i (by omega)]
    simp only [x86.avx512f._mm512_set_epi64, WP.spec_ok]
    intro k hk
    interval_cases k <;> exact word_unsigned _
  get a k h := by
    have h : k.val < 8 := h
    -- The register that holds lane `k`, and the AVX2 `get` on it.
    have half : ∀ (b : x86.__m256i), (∀ j < 4, avx2Lawful.lane b j =
        word (a.lane (Fin.ofNat 8 (4 * (k.val / 4) + j)))) →
        (do let i ← k % 4#usize; __m256i.Insts.LibxmssKernelsLane.get b i)
          ⦃ r => word r = word (a.lane (Fin.ofNat 8 k.val)) ⦄ := by
      intro b hb
      refine WP.spec_bind (UScalar.rem_spec k (y := 4#usize) (by simp)) fun i hi ↦ ?_
      have hi : i.val = k.val % 4 := by simpa using hi
      have hi4 : i.val < 4 := by omega
      refine WP.spec_mono (avx2Lawful.get b i hi4) fun r hr ↦ ?_
      rw [hr, hb i.val hi4, hi, Nat.div_add_mod]
    simp only [__m512i.Insts.LibxmssKernelsLane.get, x86.avx512f._mm512_castsi512_si256,
      x86.avx512f._mm512_extracti64x4_epi64, imm8_eq 1#i32 1 rfl (by decide)]
    by_cases h4 : k.val < 4
    · rw [ite_eq_left (by scalar_tac), bind_ok]
      refine half _ fun j hj ↦ ?_
      rw [Nat.div_eq_of_lt h4]
      interval_cases j <;> rfl
    · rw [ite_eq_right (by scalar_tac), bind_ok]
      refine half _ fun j hj ↦ ?_
      rw [show k.val / 4 = 1 by omega]
      interval_cases j <;> rfl
  shl a n h := by
    simp only [__m512i.Insts.LibxmssKernelsLane.shl, lift, bind_ok, x86.sse2._mm_cvtsi32_si128,
      x86.avx512f._mm512_sll_epi64, WP.spec_ok]
    intro k _
    refine Eq.trans ?_ (word_sll a.lane _ _ h)
    exact congrArg (fun m ↦ word (ofLanes64 (Lanes64.sll _ m) _)) (count_val n)
  shr a n h := by
    simp only [__m512i.Insts.LibxmssKernelsLane.shr, lift, bind_ok, x86.sse2._mm_cvtsi32_si128,
      x86.avx512f._mm512_srl_epi64, WP.spec_ok]
    intro k _
    refine Eq.trans ?_ (word_srl a.lane _ _ h)
    exact congrArg (fun m ↦ word (ofLanes64 (Lanes64.srl _ m) _)) (count_val n)
  xor a b := (WP.spec_ok _).2 fun _ _ ↦ rfl
  xor3 a b c := by
    simp only [__m512i.Insts.LibxmssKernelsLane.xor3, x86.avx512f._mm512_ternarylogic_epi64,
      WP.spec_ok, imm8_eq 150#i32 0x96 rfl (by decide)]
    exact fun _ _ ↦ word_ternary_xor a.lane b.lane c.lane _
  xor_rotated a b := by
    simp only [__m512i.Insts.LibxmssKernelsLane.xor_rotated, x86.avx512f._mm512_rol_epi64,
      x86.avx512f._mm512_xor_si512, bind_ok, WP.spec_ok, imm8_eq 1#i32 1 rfl (by decide)]
    exact fun _ _ ↦ congrArg (word _ ^^^ ·) (rotateLeft_eq _ 1 (by decide))
  xor_rotate l r n hl hr h0 h a b := by
    simp only [__m512i.Insts.LibxmssKernelsLane.xor_rotate, x86.avx512f._mm512_ror_epi64,
      x86.avx512f._mm512_xor_si512, bind_ok, WP.spec_ok,
      imm8_eq r (64 - n) (by omega) (by omega)]
    exact fun _ _ ↦ rotateRight_eq _ n h0 h
  chi a b c := by
    simp only [__m512i.Insts.LibxmssKernelsLane.chi, x86.avx512f._mm512_ternarylogic_epi64,
      WP.spec_ok, imm8_eq 210#i32 0xd2 rfl (by decide)]
    exact fun _ _ ↦ word_ternary_chi a.lane b.lane c.lane _

end libxmss.Proofs
