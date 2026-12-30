/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Kim Morrison, Sebastian Ullrich

From `LeanChecker.lean` of Lean 4.36, `replayFromImports`. Changed: it takes modules as arguments only, checks
each in turn, does not free their memory, and prints how many declarations each has.
-/
import Lean.Replay

/-! Runs Lean's kernel again on every definition and theorem of the given compiled modules, over
what they import. It catches declarations that never went through the kernel.

Usage: lake env lean --run ../scripts/recheck.lean Module…     (from verification/lean/)

This is `leanchecker`, without its `freeRegions`: the one of Lean 4.36 crashes when it checks
more than one module, and `Libxmss.Proofs.Keccak` always brings the modules below it. -/

open Lean

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  for module in args do
    let file ← findOLean module.toName
    let mut files := #[file]
    for level in [OLeanLevel.server, .private] do
      let part := level.adjustFileName file
      if ← part.pathExists then files := files.push part
    let parts ← readModuleDataParts files
    let some (first, _) := parts[0]? | throw <| IO.userError s!"{file} is empty"
    -- The last part has all the constants of the others.
    let some (last, _) := parts.back? | throw <| IO.userError s!"{file} is empty"
    let (_, imports) ← (importModulesCore first.imports).run
    let env ← finalizeImport imports first.imports {} 0 false false (isModule := true)
    let constants := Std.HashMap.ofList (last.constNames.zip last.constants).toList
    discard <| env.toKernelEnv.replay constants
    IO.println s!"{module}: {constants.size} declarations"
  return if args.isEmpty then 1 else 0
