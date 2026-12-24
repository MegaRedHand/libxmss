# libxmss (Rust) = lean-xmss-specs (Lean), through Charon and Aeneas.
#
#   make extract   regenerates lean/Libxmss/Code/ from ../crates/xmss
#   make check-model
#                  fails if the committed model is not the one of the current Rust code
#   make proofs    builds the proofs and checks the axioms of the main theorems

CHARON ?= charon
AENEAS ?= aeneas
OUT ?= lean
AENEAS_FLAGS := -backend lean -dest $(OUT) -split-files -loops-to-rec -all-computable
LLBC := $(CURDIR)/libxmss.llbc

.PHONY: extract check-model proofs clean

extract:
	cd ../crates/xmss && $(CHARON) cargo --preset=aeneas --start-from crate::keccak::keccak_f \
	  --start-from crate::scheme::keygen --start-from crate::scheme::sign \
	  --start-from crate::scheme::verify \
	  --dest-file=$(LLBC)
	$(AENEAS) $(AENEAS_FLAGS) $(LLBC) -subdir /Libxmss/Code -namespace libxmss

check-model:
	rm -rf .check-model && mkdir -p .check-model/Libxmss
	$(MAKE) extract OUT=.check-model
	diff -r lean/Libxmss/Code .check-model/Libxmss/Code
	rm -rf .check-model

proofs:
	cd lean && lake build && lake env lean Axioms.lean 2>&1 \
	  | python3 -I ../scripts/check_axioms.py Axioms.lean

clean:
	rm -f $(LLBC)
