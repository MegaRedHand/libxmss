import Libxmss.Proofs.Lanes.Scalar

/-! # The NEON kernel is lawful, by the models of its instructions in `Code/FunsExternal.lean` -/

open Aeneas Aeneas.Std Result
open leanXMSS

namespace libxmss.Proofs

/-- USHL shifts by the amount modulo `2^8`, as a signed number. -/
theorem ushl_eq (x : Std.U64) (n : Std.I64) (s : ℤ) (hn : n.val = s) (h1 : -64 < s) (h2 : s < 64) :
    word (ushl x n) = if 0 ≤ s then ⟨x.bv <<< s.toNat⟩ else ⟨x.bv >>> (-s).toNat⟩ := by
  have : (n.bv.setWidth 8).toInt = s := by
    rw [BitVec.toInt_setWidth, ← Int.bmod_bmod_of_dvd (m := 2 ^ 64) (by norm_num),
      ← BitVec.toInt_eq_toNat_bmod, show n.bv.toInt = s from hn]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold ushl
  rw [this]
  dsimp only
  split_ifs <;> rfl

theorem word_ushl (x : Std.U64) (i : Std.I64) (n : ℕ) (hi : i.val = n) (h : n < 64) :
    word (ushl x i) = word x <<< n.toUInt64 := by
  rw [ushl_eq x i n hi (by omega) (by omega), ite_eq_left (by omega), Int.toNat_natCast]
  exact ofBitVec_shl x.bv n h

theorem word_ushl_neg (x : Std.U64) (i : Std.I64) (n : ℕ) (hi : i.val = -n) (h : n < 64) :
    word (ushl x i) = word x >>> n.toUInt64 := by
  rw [ushl_eq x i (-n) hi (by omega) (by omega)]
  obtain rfl | h0 := Nat.eq_zero_or_pos n
  · simp [word]
  · rw [ite_eq_right (by omega), neg_neg, Int.toNat_natCast]
    exact ofBitVec_shr x.bv n h

theorem hcast_val (n : Std.U32) (h : n.val < 64) : (UScalar.hcast .I64 n).val = n.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp) (by simp; omega)

open _root_.core.core_arch libxmss.core.core_arch.arm_shared.neon in
/-- The NEON kernel. -/
def neonLawful : Lawful uint64x2_t.Insts.LibxmssKernelsLane where
  width := 2
  width_dvd := by decide
  WIDTH := by simp [uint64x2_t.Insts.LibxmssKernelsLane.WIDTH]
  HOLDS_A_STATE := ⟨_, rfl⟩
  lane x k := if k = 0 then word x.lane0 else word x.lane1
  splat x := by simp [uint64x2_t.Insts.LibxmssKernelsLane.splat,
    arm_shared.neon.generated.vdupq_n_u64]
  load x i h := by
    have hl : i.val + 2 ≤ x.val.length := by simpa using h
    refine WP.spec_bind (Slice.index_usize_spec x i (by scalar_tac)) fun a ha ↦ ?_
    rw [arm_shared.neon.generated.vcreate_u64, bind_ok]
    refine WP.spec_bind (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac)) fun j hj ↦ ?_
    have hj : j.val = i.val + 1 := by simpa using hj
    refine WP.spec_bind (Slice.index_usize_spec x j (by scalar_tac)) fun b hb ↦ ?_
    simp only [arm_shared.neon.generated.vcreate_u64, bind_ok,
      arm_shared.neon.generated.vcombine_u64, WP.spec_ok]
    intro k hk
    interval_cases k
    · simp [ha, show i.val < x.val.length by omega]
    · simp [hb, hj, show i.val + 1 < x.val.length by omega]
  get a k h := by
    by_cases h0 : k.val = 0
    · have : k = 0#usize := by scalar_tac
      simp [uint64x2_t.Insts.LibxmssKernelsLane.get, arm_shared.neon.generated.vgetq_lane_u64, this]
    · have : ¬ k = 0#usize := by scalar_tac
      simp [uint64x2_t.Insts.LibxmssKernelsLane.get,
        arm_shared.neon.generated.vgetq_lane_u64, this, h0]
  shl a n h := by
    simp only [uint64x2_t.Insts.LibxmssKernelsLane.shl, lift, bind_ok,
      arm_shared.neon.generated.vdupq_n_s64,
      arm_shared.neon.generated.vshlq_u64, WP.spec_ok]
    intro k _
    simp only [word_ushl _ _ _ (hcast_val n h) h]
    split_ifs <;> rfl
  shr a n h := by
    have hc := hcast_val n h
    simp only [uint64x2_t.Insts.LibxmssKernelsLane.shr, lift, bind_ok]
    refine WP.spec_bind (IScalar.neg_step (UScalar.hcast .I64 n) ?_) fun i hi ↦ ?_
    · intro hm
      have : IScalar.min .I64 = -2 ^ 63 := by simp [I64.min, I64.numBits]
      rw [hm, this] at hc
      omega
    simp only [arm_shared.neon.generated.vdupq_n_s64, bind_ok,
      arm_shared.neon.generated.vshlq_u64, WP.spec_ok]
    intro k _
    simp only [word_ushl_neg _ i _ (by rw [hi, hc]) h]
    split_ifs <;> rfl
  xor a b := by
    simp only [uint64x2_t.Insts.LibxmssKernelsLane.xor,
      arm_shared.neon.generated.veorq_u64, WP.spec_ok]
    intro k _
    split_ifs <;> rfl
  xor3 a b c := by
    simp only [uint64x2_t.Insts.LibxmssKernelsLane.xor3,
      aarch64.neon.generated.veor3q_u64, WP.spec_ok]
    intro k _
    split_ifs <;> rfl
  xor_rotated a b := by
    simp only [uint64x2_t.Insts.LibxmssKernelsLane.xor_rotated,
      aarch64.neon.generated.vrax1q_u64, WP.spec_ok]
    intro k _
    simp only [word_xor, word_rotate _ 1#u32 1 rfl (by decide)]
    split_ifs <;> rfl
  xor_rotate l r n hl hr h0 h a b := by
    simp only [uint64x2_t.Insts.LibxmssKernelsLane.xor_rotate,
      aarch64.neon.generated.vxarq_u64, WP.spec_ok]
    intro k _
    have : r.val.toNat = 64 - n := by omega
    simp only [word, this, rotateRight_eq _ n h0 h]
    split_ifs <;> rfl
  chi a b c := by
    simp only [uint64x2_t.Insts.LibxmssKernelsLane.chi,
      aarch64.neon.generated.vbcaxq_u64, WP.spec_ok]
    intro k _
    simp only [word_xor, word_and, word_not, UInt64.and_comm]
    split_ifs <;> rfl

end libxmss.Proofs
