import Libxmss.Proofs.Lanes.Lawful

/-! # The scalar kernel is lawful

The lemmas about shifts and rotations of words serve every kernel. -/

open Aeneas Aeneas.Std Result
open leanXMSS

namespace libxmss.Proofs

theorem ofBitVec_shl (x : BitVec 64) (n : ℕ) (h : n < 64) :
    (⟨x <<< n⟩ : UInt64) = ⟨x⟩ <<< n.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  interval_cases n <;> simp

theorem ofBitVec_shr (x : BitVec 64) (n : ℕ) (h : n < 64) :
    (⟨x >>> n⟩ : UInt64) = ⟨x⟩ >>> n.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  interval_cases n <;> simp

/-- `n` to the left is `64 - n` to the right. -/
theorem rotateRight_eq (b : BitVec 64) (n : ℕ) (h0 : 0 < n) (h : n < 64) :
    (⟨b.rotateRight (64 - n)⟩ : UInt64) = Keccak.rot ⟨b⟩ n := by
  rw [← rotateLeft_eq b n h, BitVec.rotateRight_def, BitVec.rotateLeft_def,
    Nat.mod_eq_of_lt (by omega : 64 - n < 64), Nat.mod_eq_of_lt h, Nat.sub_sub_self h.le,
    BitVec.or_comm]

/-- The scalar kernel. -/
def scalarLawful : Lawful U64.Insts.LibxmssKernelsLane where
  width := 1
  width_dvd := by decide
  WIDTH := by simp [U64.Insts.LibxmssKernelsLane.WIDTH]
  HOLDS_A_STATE := ⟨_, rfl⟩
  lane x _ := word x
  splat x := by simp [U64.Insts.LibxmssKernelsLane.splat]
  load x i h := by
    refine WP.spec_mono (Slice.index_usize_spec x i (by omega)) fun r hr k hk ↦ ?_
    obtain rfl : k = 0 := by omega
    have : i.val < x.val.length := by simpa using h
    simp [hr, this]
  get a k h := by simp [U64.Insts.LibxmssKernelsLane.get]
  shl a n h := by
    refine WP.spec_mono (U64.ShiftLeft_spec a n (by simpa using h)) fun r hr k _ ↦ ?_
    exact (congrArg UInt64.ofBitVec hr.2).trans (ofBitVec_shl a.bv n.val h)
  shr a n h := by
    refine WP.spec_mono (U64.ShiftRight_spec a n (by simpa using h)) fun r hr k _ ↦ ?_
    exact (congrArg UInt64.ofBitVec hr.2).trans (ofBitVec_shr a.bv n.val h)
  xor a b := by simp [U64.Insts.LibxmssKernelsLane.xor, word_xor]
  xor3 a b c := by simp [U64.Insts.LibxmssKernelsLane.xor3, lift, word_xor]
  xor_rotated a b := by
    simp [U64.Insts.LibxmssKernelsLane.xor_rotated, lift, word_xor,
      word_rotate _ 1#u32 1 rfl (by decide)]
  xor_rotate l r n hl hr h0 h a b := by
    have : (IScalar.hcast .U32 l).val = n := by
      rw [IScalar.hcast_val_eq, hl]; simp; omega
    simp [U64.Insts.LibxmssKernelsLane.xor_rotate, lift, word_xor, word_rotate _ _ n this h]
  chi a b c := by simp [U64.Insts.LibxmssKernelsLane.chi, lift, word_xor, word_and, word_not]

end libxmss.Proofs
