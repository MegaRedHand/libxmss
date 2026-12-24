import Libxmss.Proofs.Signer.Calls
import Libxmss.Proofs.Signer.Made
import Libxmss.Proofs.Signer.Verify
import Proof.Correctness.Fixed

/-! # The signatures of the signer verify

The specification proves that a signature verifies whatever the hashes are (`verify_signTries`).
This file takes that to Keccak-f[1600] and to the Rust code. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

/-- The specification's Keccak-256. -/
def keccakId (d : Bytes) : Id Bytes := run (Spec.keccak256 d)

/-- The specification's SHAKE256, read to the length of a call. -/
def shakeId (d : Bytes) (k : HashSig.XofRead) : Id Bytes := run (Gen.shake d k)

theorem run_keygen_gen (S : Bytes) (b : Fin (Spec.H + 1)) :
    run (Spec.keygen S b) = (Gen.keygen keccakId shakeId S b).run := by
  rw [Gen.keygen_eq]
  have h := (Gen.simulateMap keccakOracle).keygen Spec.keccak256 Gen.shake S b
  exact congrArg Id.run h

theorem run_sign_gen (sk : Spec.SecretKey) (e : ℕ) (m : Bytes) :
    run (Spec.sign sk e m) = (Gen.signTries keccakId shakeId sk e m).run.1 := by
  rw [← signTries_fst, run_map, Gen.signTries_eq]
  have h := (Gen.simulateMap keccakOracle).signTries Spec.keccak256 Gen.shake sk e m
  exact congrArg (fun x ↦ (Id.run x).1) h

theorem run_verify_gen (pk m sig : Bytes) :
    run (Spec.verify pk m sig) = (Gen.verify keccakId pk m sig).run := by
  rw [Gen.verify_eq]
  have h := (Gen.simulateMap keccakOracle).verify Spec.keccak256 pk m sig
  exact congrArg Id.run h

/-- The specification's signatures verify over Keccak-f[1600]. -/
theorem spec_correct (S : Bytes) (b : Fin (Spec.H + 1)) (e : ℕ) (m sig : Bytes)
    (h : run (Spec.sign (run (Spec.keygen S b)).2 e m) = some sig) :
    run (Spec.verify (run (Spec.keygen S b)).1 m sig) = true := by
  rw [run_keygen_gen, run_sign_gen] at h
  rw [run_keygen_gen, run_verify_gen]
  refine Gen.verify_signTries keccakId shakeId (fun d k ↦ ?_) (fun d ↦ ?_) S
    (Nat.le_of_lt_succ b.isLt) e m sig h
  · change (run (Spec.shake256 d k.bytes)).length = _
    rw [Spec.shake256, run_map]
    exact Vector.length_toList
  · change _ ≤ (run (Spec.keccak256 d)).length
    rw [Spec.keccak256, run_map, Calls.digestBytes_length]
    decide

/-- Every signature that a signer of a generated key gives verifies under its public key, whatever
calls the signer got, in whatever order. `s` is the signer that key generation made, or any other of
the same key, such as one made after a restart. -/
theorem signerAll.correct (seed : Array Std.U8 32#usize) (b : Std.U32) (g : signer.Keygen)
    (hg : KeygenHolds g seed b) (next : Std.U64) (pk : Array Std.U8 40#usize) (s0 : signer.Signer)
    (hf : signer.Keygen.finish g next = ok (some (pk, s0))) (s : signer.Signer) (hs : SignerHolds s)
    (hk : secretKey s.key = secretKey s0.key) (calls : List Call)
    (hc : ∀ c ∈ calls, c.Allowed) :
    signerAll s calls ⦃ (out, _) => ∀ i e m x, Signed calls out i e m x →
      signer.verify pk.to_slice m.to_slice x.to_slice = ok true ⦄ := by
  obtain ⟨-, -, hb, hrun⟩ := Keygen.finish.holds seed b g hg next pk s0 hf
  have hpk : bytes pk.val = (run (Spec.keygen (bytes seed.val) ⟨b.val, hb⟩)).1 := by rw [← hrun]
  have hsk : secretKey s.key = (run (Spec.keygen (bytes seed.val) ⟨b.val, hb⟩)).2 := by
    rw [← hrun, hk]
  refine WP.spec_mono (signerAll.spec s hs calls hc) fun (out, _) ⟨_, _, h⟩ i e m x hx ↦ ?_
  have hsig := h.spec i e m x hx
  obtain ⟨r, hr, hv⟩ := exists_ok (signer.verify.spec pk.to_slice m.to_slice x.to_slice)
  rw [Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, hpk,
    spec_correct _ _ e.val _ _ (hsk ▸ hsig)] at hv
  rw [hr, hv]

end libxmss.Proofs
