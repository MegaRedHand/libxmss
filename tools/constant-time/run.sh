#!/bin/sh
# Runs the test in a Linux container, on an AArch64 machine with Docker.
set -eu
cd "$(dirname "$0")/../.."
docker run --rm -v "$PWD":/src:ro -e CARGO_TARGET_DIR=/tmp/target rust:1.97-bookworm sh -euc '
  apt-get -qq update >/dev/null && apt-get -qq install -y valgrind >/dev/null 2>&1
  cp -r /src/crates /src/tools /src/Cargo.toml /tmp/ && cd /tmp/tools/constant-time
  cargo build --release 2>&1 | tail -1
  check() { valgrind -q --error-exitcode=1 /tmp/target/release/constant-time "$@"; }
  check && echo "nothing depends on the seed"
  if check leak >/tmp/leak 2>&1; then echo "the planted leak was not found"; exit 1; fi
  grep -m1 "depends on uninitialised" /tmp/leak && echo "the planted leak is found"'
