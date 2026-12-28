import Libxmss.Proofs.Hash
import EthVRF.Spec.LeanVrf

/-!
# SHAKE256 of the leanVRF specification

The specification of leanVRF has its own Keccak-f[1600] and SHAKE256. They are those of leanXMSS.
-/

open leanXMSS leanXMSS.Spec leanXMSS.Model libxmss.Proofs.Hash

namespace libxmss.Proofs.Vrf

/-- The two are equal by unfolding, but not in a proof that unfolds them many times. -/
theorem keccakF1600_eq (s : KeccakState) :
    EthXmss.Semantics.keccakF1600 s = Keccak.keccakF1600 s := by
  rfl

attribute [local irreducible] EthXmss.Semantics.keccakF1600 Keccak.keccakF1600

theorem absorbBlock_eq (s : KeccakState) (block : Bytes) :
    Id.run (EthXmss.Protocol.KeccakHash.absorbBlockWith
        (fun s ↦ pure (EthXmss.Semantics.keccakF1600 s)) s block) =
      run (Keccak.absorbBlockWith queryPermutation s block) := by
  rw [Keccak.absorbBlockWith, run_query, ← keccakF1600_eq]
  rfl

theorem absorbWith_eq (n : ℕ) : ∀ (s : KeccakState) (d : Bytes),
    Id.run (EthVRF.Shake.absorbWith (fun s ↦ pure (EthXmss.Semantics.keccakF1600 s)) n s d) =
      run (Keccak.absorbWith queryPermutation 0x1f n s d) := by
  induction n with
  | zero => exact fun s d ↦ absorbBlock_eq s _
  | succ n ih =>
    intro s d
    rw [Keccak.absorbWith, run_bind, ← ih, EthVRF.Shake.absorbWith, Id.run_bind, absorbBlock_eq]
    rfl

theorem rateBytes_eq (s : KeccakState) :
    EthVRF.Shake.rateBytes s = (List.range 136).map (stateByte s) := by
  rfl

theorem squeezeWith_eq (n : ℕ) : ∀ s : KeccakState,
    Id.run (EthVRF.Shake.squeezeWith (fun s ↦ pure (EthXmss.Semantics.keccakF1600 s)) n s) =
      (List.range (136 * (n + 1))).map (outByte s) := by
  induction n with
  | zero =>
    intro s
    refine (rateBytes_eq s).trans (List.map_congr_left fun j hj ↦ ?_)
    have : j < 136 := List.mem_range.1 hj
    rw [outByte, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
    rfl
  | succ n ih =>
    intro s
    rw [EthVRF.Shake.squeezeWith, Id.run_bind, Id.run_bind, Id.run_pure, Id.run_pure, ih,
      keccakF1600_eq, rateBytes_eq, show 136 * (n + 1 + 1) = 136 + 136 * (n + 1) by ring, List.range_add,
      List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun j hj ↦ ?_)
      (List.map_congr_left fun j _ ↦ ?_)
    · have : j < 136 := List.mem_range.1 hj
      rw [outByte, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
      rfl
    · rw [Function.comp_apply, outByte, outByte, Nat.add_div_left _ (by decide),
        Nat.add_mod_left, Function.iterate_succ_apply]

/-- SHAKE256 is the one of leanXMSS. -/
theorem shake256_eq (d : Bytes) (L : ℕ) :
    EthVRF.Shake.shake256 d L = run (Spec.shake256 d L) := by
  rw [run_shake256, ← absorbWith_eq]
  rcases Nat.eq_zero_or_pos L with rfl | h
  · rfl
  · have : EthVRF.Shake.shake256 d L = (Id.run (EthVRF.Shake.squeezeWith
        (fun s ↦ pure (EthXmss.Semantics.keccakF1600 s)) ((L - 1) / 136)
        (Id.run (EthVRF.Shake.absorbWith (fun s ↦ pure (EthXmss.Semantics.keccakF1600 s))
          (d.length / 136) (Vector.replicate 25 0) d)))).take L := by
      unfold EthVRF.Shake.shake256 EthVRF.Shake.shake256With
      rw [ite_eq_right (by omega)]
      rfl
    rw [this, squeezeWith_eq, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]

end libxmss.Proofs.Vrf
