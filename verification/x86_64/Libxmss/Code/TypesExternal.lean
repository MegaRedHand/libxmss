module


public import Aeneas

/-! The vector types of the kernels, as their lanes. Written by hand: part of what is trusted. -/

@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048

/-- 2 64-bit lanes, lane 0 first. -/
@[rust_type "core::core_arch::x86::__m128i"]
structure core.core_arch.x86.__m128i where
  lane : Fin 2 → Std.U64

/-- 4 64-bit lanes, lane 0 first. -/
@[rust_type "core::core_arch::x86::__m256i"]
structure core.core_arch.x86.__m256i where
  lane : Fin 4 → Std.U64

/-- 8 64-bit lanes, lane 0 first. -/
@[rust_type "core::core_arch::x86::__m512i"]
structure core.core_arch.x86.__m512i where
  lane : Fin 8 → Std.U64
