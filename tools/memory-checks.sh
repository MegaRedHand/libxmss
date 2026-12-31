#!/bin/sh
# Looks for undefined behaviour, bad accesses to memory and data races. Any of: miri address thread fuzz (all by
# default). Needs a nightly toolchain with miri and rust-src, and cargo-fuzz for the last.
set -eu
cd "$(dirname "$0")/.."
NIGHTLY=${NIGHTLY:-nightly-2026-11-30}
HOST=$(rustc -vV | sed -n 's/^host: //p')

# The engines of x86-64, on any computer. Miri has no model of one of the Arm kernel's instructions.
miri() {
  avx2=+avx2,+bmi1,+bmi2
  for features in $avx2 $avx2,+avx512f,+avx512vl,+avx512dq; do
    RUSTFLAGS="-Ctarget-feature=$features" cargo "+$NIGHTLY" miri run -q -p libxmss \
      --target x86_64-unknown-linux-gnu --example engines
  done
  cargo "+$NIGHTLY" miri test -q -p libxmss --target x86_64-unknown-linux-gnu --test wipe
}

# Everything but tests/stack.rs, which reads below its own stack on purpose.
FLAGS=
sanitizer() {
  kind=$1; shift
  RUSTFLAGS="-Zsanitizer=$kind $FLAGS" CARGO_TARGET_DIR="target/$kind" cargo "+$NIGHTLY" test --release -p libxmss \
    --target "$HOST" "$@"
}
address() { sanitizer address --lib --test counter --test engines --test keccak --test no_threads --test scheme \
  --test signer --test vrf --test wipe; }
# It must see the standard library's synchronization, so this builds it again.
# On Arm Linux that also instruments the functions for atomics that ThreadSanitizer calls while it starts, and every
# program crashes before `main`: without outline-atomics nothing uses them.
thread() {
  case $HOST in aarch64-*-linux-*) FLAGS=-Ctarget-feature=-outline-atomics ;; esac
  sanitizer thread -Zbuild-std --test engines --test no_threads --test signer --test vrf
  FLAGS=
}

# cargo-fuzz builds with AddressSanitizer. A minute each only notices what is easy to find.
fuzz() {
  for target in signer verify vrf; do
    cargo "+$NIGHTLY" fuzz run "$target" -- "-max_total_time=${SECONDS_EACH:-60}"
  done
}

[ $# -gt 0 ] || set -- miri address thread fuzz
for check; do
  case $check in
    miri | address | thread | fuzz) echo "== $check"; $check ;;
    *) echo "no such check: $check" >&2; exit 2 ;;
  esac
done
