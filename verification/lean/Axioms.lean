import Libxmss

/-! The main theorems. `make proofs` fails if one is missing or uses an axiom other than Lean's
three standard ones. -/

open libxmss.Proofs

#print axioms keccak_f.spec
#print axioms Sponge.keccak256.spec
#print axioms Sponge.shake256.spec
#print axioms keygen.spec
#print axioms sign.spec
#print axioms signAll.spec
#print axioms signAll.deterministic
#print axioms sign.eq_of_secretKey_eq
#print axioms verify.spec

-- The fast API: `signer`.
#print axioms permute.spec
#print axioms Keygen.new.spec
#print axioms Keygen.resume.spec
#print axioms Keygen.advance.spec
#print axioms Keygen.finish.spec
#print axioms Keygen.makes_signer
#print axioms Keygen.restart
#print axioms Signer.new.spec
#print axioms Signer.prepare.spec
#print axioms Signer.with_threads.spec
#print axioms Signer.sign.spec
#print axioms Signer.sign_again.spec
#print axioms signerAll.spec
#print axioms signerAll.once
#print axioms signerAll.restart
#print axioms signerAll.deterministic
#print axioms signerAll.correct
#print axioms Claim.new.spec
#print axioms Engine.verify.spec
#print axioms Engine.verify.refuses
#print axioms signer.verify.spec
#print axioms signer.verify_batch.spec

-- leanVRF: its specification in Lean, over all slots, against the official one.
#print axioms Vrf.shake256_eq
#print axioms Vrf.secret_official
#print axioms Vrf.root_official
#print axioms Vrf.proof_official
