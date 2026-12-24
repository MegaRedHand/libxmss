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
