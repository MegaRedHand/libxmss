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
#print axioms Keygen.finish_registered.spec
-- With any nodes that `Keygen::new` accepts, also wrong ones.
#print axioms Keygen.new.ok
#print axioms Keygen.advance.any
#print axioms Keygen.finish.any
#print axioms Keygen.finish_registered.any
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

-- The fast leanVRF: `vrf`.
#print axioms Vrf.Keygen.new.spec
#print axioms Vrf.Keygen.nodes.spec
#print axioms Vrf.Keygen.start.spec
#print axioms Vrf.Keygen.resume.spec
#print axioms Vrf.Keygen.left.spec
#print axioms Vrf.Keygen.advance.spec
#print axioms Vrf.Keygen.finish.spec
#print axioms Vrf.Keygen.makes_key
#print axioms Vrf.Key.root_spec
#print axioms Vrf.Key.prove.spec
#print axioms Vrf.Key.prepare_spec
#print axioms Vrf.Key.to_bytes.spec
#print axioms Vrf.Key.from_bytes.spec
#print axioms Vrf.Key.reload.spec
#print axioms Vrf.keyAll.spec
#print axioms Vrf.Key.prove.verifies
#print axioms Vrf.Claim.new.spec
#print axioms Vrf.verify.spec
#print axioms Vrf.verify_batch.spec
-- With any nodes that `Keygen::new` accepts, or a cache has, also wrong ones: every call returns.
#print axioms Vrf.Keygen.new.ok
#print axioms Vrf.Keygen.advance.any
#print axioms Vrf.Keygen.finish.any
#print axioms Vrf.Key.root.spec
#print axioms Vrf.Key.prepare.spec
#print axioms Vrf.Key.prove.any
#print axioms Vrf.Key.to_bytes.any
