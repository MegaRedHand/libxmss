# libxmss (Rust) = lean-xmss-specs (Lean), through Charon and Aeneas.
#
#   make extract   regenerates lean/Libxmss/Code/ from ../crates/xmss
#   make proofs    builds the proofs and checks the axioms of the main theorems

CHARON ?= charon
AENEAS ?= aeneas
AENEAS_FLAGS := -backend lean -dest lean -split-files -loops-to-rec -all-computable
LLBC := $(CURDIR)/libxmss.llbc

.PHONY: extract proofs clean

extract:
	cd ../crates/xmss && $(CHARON) cargo --preset=aeneas --start-from crate::keccak::keccak_f \
	  --dest-file=$(LLBC)
	$(AENEAS) $(AENEAS_FLAGS) $(LLBC) -subdir /Libxmss/Code -namespace libxmss

proofs:
	cd lean && lake build && lake env lean Axioms.lean 2>&1 \
	  | python3 -I ../scripts/check_axioms.py Axioms.lean

clean:
	rm -f $(LLBC)
