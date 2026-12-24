import KrakenCrossCheck

/-! `make kraken-crosscheck` fails if one of these is missing or uses an axiom other than Lean's
three standard ones. -/

open KrakenCrossCheck

#print axioms toBits_ofBits
#print axioms ofBits_toBits
#print axioms add_eq
#print axioms xor_eq
#print axioms or_eq
#print axioms andnot_eq
#print axioms sll_eq
#print axioms srl_eq
#print axioms count_eq
#print axioms ror_eq
#print axioms ternary_eq
#print axioms movd_eq
#print axioms immediate_eq
#print axioms add_interp
#print axioms xor_interp
#print axioms or_interp
#print axioms andnot_interp
#print axioms sll_interp
#print axioms srl_interp
#print axioms sllBy_interp
#print axioms srlBy_interp
#print axioms ror_interp
#print axioms ternary_interp
#print axioms movd_interp
