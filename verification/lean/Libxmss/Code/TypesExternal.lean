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

/-- Two 64-bit lanes, lane 0 first. -/
@[rust_type "core::core_arch::arm_shared::neon::uint64x2_t"]
structure core.core_arch.arm_shared.neon.uint64x2_t where
  lane0 : Std.U64
  lane1 : Std.U64

/-- One 64-bit lane. -/
@[rust_type "core::core_arch::arm_shared::neon::uint64x1_t"]
structure core.core_arch.arm_shared.neon.uint64x1_t where
  lane0 : Std.U64

/-- Two signed 64-bit lanes, lane 0 first. -/
@[rust_type "core::core_arch::arm_shared::neon::int64x2_t"]
structure core.core_arch.arm_shared.neon.int64x2_t where
  lane0 : Std.I64
  lane1 : Std.I64
