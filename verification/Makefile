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
#   make vrf-vectors
#                  leanVM, the official specification of leanVRF in Python and the one in Lean must agree
#                  on ../crates/xmss/tests/vectors/vrf.txt. It downloads the official one
#   make test-scripts
#                  tests the scripts of these checks
#   make memory-checks
#                  Miri, AddressSanitizer, ThreadSanitizer and a minute of each fuzz target: see
#                  ../tools/memory-checks.sh
#   make proofs    builds the proofs about both models, and checks the axioms and the statements of the
#                  main theorems. PROJECTS=lean or PROJECTS=.x86_64 for one of them
#   make statements
#                  accepts the current statements: rewrites lean/Statements.txt
#   make recheck   runs Lean's kernel again on the compiled proofs, with the same PROJECTS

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

.PHONY: vrf-vectors assemble-x86_64 instructions kraken-crosscheck extract extract-aarch64 extract-x86_64 check-model \
  proofs statements recheck difftest planted-bugs memory-checks test-scripts clean

# The code that is not translated, and why, is in lean/Libxmss/Code/FunsExternal.lean.
START := keccak::keccak_f scheme::keygen scheme::sign scheme::verify signer vrf
OPAQUE := core::core_arch crate::parallel crate::dispatch::_::detect crate::wipe::wipe crate::wipe::wipe_stack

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
	cd .x86_64 && lake build Libxmss.Code.FunsExternal && ../instructions/target/release/instructions \
	  | lake env lean --run Instructions.lean $(PARTIAL)
else
	cd lean && lake build Libxmss.Code.FunsExternal && ../instructions/target/release/instructions \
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

# The two Lean projects, one for each model. They share Axioms.lean and Statements.txt, so the same
# theorems hold for both.
PROJECTS ?= lean .x86_64

proofs: assemble-x86_64 $(PROJECTS:%=proofs-%)

proofs-%:
	cmp lean/Axioms.lean $*/Axioms.lean && cmp lean/Statements.txt $*/Statements.txt
	python3 -I scripts/check_source.py $*
	cd $* && lake build && lake env lean Axioms.lean 2>&1 \
	  | python3 -I ../scripts/check_axioms.py Axioms.lean
	cd $* && python3 -I ../scripts/check_statements.py

statements:
	cd lean && lake build && python3 -I ../scripts/check_statements.py --update

recheck: assemble-x86_64 $(PROJECTS:%=recheck-%)

# Every module by its name: a compiled file may be left from a source that is gone. Three in each
# process, which does not free what the modules import: five need 15 GB, all that a runner of CI has.
recheck-%:
	cd $* && lake build && find Libxmss -name '*.lean' | sort | sed 's/\.lean$$//; s|/|.|g' \
	  | xargs -n 3 lake env lean --run ../scripts/recheck.lean

difftest:
	cd lean && lake build
	cd difftest && cargo test --release -- --nocapture

VRF_VECTORS := ../crates/xmss/tests/vectors/vrf.txt

vrf-vectors:
	cd vrf-vectors && cargo run --release --locked | cmp - ../$(VRF_VECTORS)
	python3 -I vrf-vectors/check.py $(VRF_VECTORS)
	cd lean && lake exe vrf-vectors < ../$(VRF_VECTORS)

planted-bugs:
	python3 -I scripts/planted_bugs.py

memory-checks:
	../tools/memory-checks.sh

test-scripts:
	python3 -I -B -m unittest discover -s scripts -p 'test_*.py'

clean:
	rm -f *.llbc
