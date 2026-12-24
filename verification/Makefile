# libxmss (Rust) = lean-xmss-specs (Lean), through Charon and Aeneas.
#
#   make extract   regenerates the two models, lean/ and x86_64/Libxmss/Code/, from ../crates/xmss
#   make check-model
#                  fails if the committed model is not the one of the current Rust code, or if
#                  that code depends on the configuration it is built in
#   make difftest  runs the Rust, its model and the specification on the same inputs
#   make planted-bugs
#                  plants bugs one at a time: the tests and the proofs must catch them
#   make instructions
#                  compares the models of the vector instructions with this computer's CPU
#   make kraken-crosscheck
#                  proves that the models of the x86-64 vector instructions are the ones of Kraken,
#                  a semantics of x86-64 written by others, for the instructions that it has
#   make test-scripts
#                  tests the scripts of these checks
#   make proofs    builds the proofs, and checks the axioms and the statements of the main theorems
#   make statements
#                  accepts the current statements: rewrites lean/Statements.txt
#   make recheck   runs Lean's kernel again on the compiled proofs

# The model is the release build's, the one we ship, plus the overflow checks that a release build
# leaves out. A proof that the model never panics then also proves that nothing overflows, and
# without overflows a release build with the checks and one without them compute the same.

CHARON ?= charon
AENEAS ?= aeneas
# Where the models go: nowhere special, or a folder to compare them from.
OUT ?=
# Any system: the code depends on the architecture only.
TARGET ?= $(shell rustc -vV | sed -n 's/^host: [^-]*-//p')
AENEAS_FLAGS := -backend lean -split-files -loops-to-rec -all-computable

# The Lean project of the x86-64 model, whose proofs are lean/'s except for the kernels.
assemble-x86_64:
	./scripts/assemble_x86_64.sh

.PHONY: assemble-x86_64 instructions kraken-crosscheck extract extract-aarch64 extract-x86_64 check-model \
  proofs statements recheck difftest planted-bugs test-scripts clean

# The code that is not translated, and why, is in lean/Libxmss/Code/FunsExternal.lean.
START := keccak::keccak_f scheme::keygen scheme::sign scheme::verify signer
OPAQUE := core::core_arch crate::parallel crate::dispatch::_::detect crate::wipe::wipe

extract: extract-aarch64 extract-x86_64

# One model for each architecture: the kernels differ, and so does the code that chooses one.
extract-aarch64: DIR := lean
extract-x86_64: DIR := x86_64
extract-aarch64 extract-x86_64: extract-%:
	cd ../crates/xmss && CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS=true $(CHARON) cargo --preset=aeneas \
	  $(START:%=--start-from crate::%) $(OPAQUE:%=--opaque %) \
	  --dest-file=$(CURDIR)/$*.llbc -- --release --target $*-$(TARGET)
	$(AENEAS) $(AENEAS_FLAGS) -dest $(OUT)$(DIR) $(CURDIR)/$*.llbc -subdir /Libxmss/Code -namespace libxmss

# The models of the vector instructions against this computer's CPU. PARTIAL=--partial accepts a CPU
# that lacks some of them.
PARTIAL ?=
ARCH ?= $(shell uname -m)

instructions:
	cd instructions && cargo build --release
ifeq ($(ARCH),x86_64)
	./scripts/assemble_x86_64.sh
	cd .x86_64 && lake build Libxmss.Code.Funs && ../instructions/target/release/instructions \
	  | lake env lean --run Instructions.lean $(PARTIAL)
else
	cd lean && lake build Libxmss.Code.Funs && ../instructions/target/release/instructions \
	  | lake env lean --run Instructions.lean $(PARTIAL)
endif

kraken-crosscheck:
	cd kraken-crosscheck && lake build && lake env lean Axioms.lean 2>&1 \
	  | python3 -I ../scripts/check_axioms.py Axioms.lean

check-model:
	python3 -I scripts/check_cfg.py ../crates/xmss
	rm -rf .check-model && mkdir -p .check-model/lean/Libxmss .check-model/x86_64/Libxmss
	$(MAKE) extract OUT=.check-model/
	for model in lean x86_64; do \
	  diff -r -x TypesExternal.lean -x FunsExternal.lean -x Lanes64.lean $$model/Libxmss/Code \
	    .check-model/$$model/Libxmss/Code || exit 1; done
	rm -rf .check-model

proofs:
	python3 -I scripts/check_source.py lean
	cd lean && lake build && lake env lean Axioms.lean 2>&1 \
	  | python3 -I ../scripts/check_axioms.py Axioms.lean
	cd lean && python3 -I ../scripts/check_statements.py

statements:
	cd lean && lake build && python3 -I ../scripts/check_statements.py --update

# Every module by its name: a compiled file may be left from a source that is gone.
recheck:
	cd lean && lake build && lake env lean --run ../scripts/recheck.lean \
	  $$(find Libxmss -name '*.lean' | sort | sed 's/\.lean$$//; s|/|.|g')

difftest:
	cd lean && lake build
	cd difftest && cargo test --release -- --nocapture

planted-bugs:
	python3 -I scripts/planted_bugs.py

test-scripts:
	python3 -I -B -m unittest discover -s scripts -p 'test_*.py'

clean:
	rm -f *.llbc
