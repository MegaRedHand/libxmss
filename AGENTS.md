# Working on libxmss

1. Read [ROADMAP.md](ROADMAP.md): "Now, next", the rules and your task's row. If the task's needs
   are not done, stop and say which.
2. Pull `main` and check that nobody has started it.
3. Write its done-when check first and see it fail.
4. Do the task and nothing else. Other problems become new rows or issues.
5. In the same commit: the proof, the row in [docs/guarantees.md](docs/guarantees.md), a line in
   [CHANGELOG.md](CHANGELOG.md), and the task's row removed from the roadmap.
6. Run `cargo fmt`, `cargo clippy`, `cargo test --release`, and for proven code `make -C verification
   extract check-model proofs`, after `make -C verification statements` if a statement changed on
   purpose, and `make -C verification memory-checks` for `unsafe` or threads. CI is off, so nothing else will.
   Commit to `main`, and report what was checked and what was not.

Scope, the public API, the trusted base and the spec pin are the owner's decisions. Bring options
and a recommendation, and record the answer in [docs/decisions.md](docs/decisions.md).

Write Rust that Aeneas can translate: loops by index instead of iterator chains, no closures that
capture `&mut`, no `unsafe` outside the instruction wrappers. Commits are signed.
