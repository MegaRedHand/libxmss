module
public import Aeneas
public import Libxmss.Code.Types

/-! The functions that Aeneas does not translate. Written by hand: part of what is trusted.

* The Arm instructions, from Arm's pseudocode. `make instructions` compares them with a CPU.
* `wipe` and `wipe_stack` overwrite secrets with zeros. Only the `drop` functions call them, which the
  model of the other functions leaves out: no theorem is about them.
* `Engine::detect` returns some dispatch. Nothing is assumed about which.
* `parallel::search`, `parallel::roots` and `parallel::vrf_nodes` are left without a definition. The theorems
  about several threads assume what they return, in their statement.
-/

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
open libxmss

/-- [core::core_arch::aarch64::neon::generated::vbcaxq_u64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/aarch64/neon/generated.rs', lines 1019:0-1019:76
    Name pattern: [core::core_arch::aarch64::neon::generated::vbcaxq_u64]
    Visibility: public -/
@[rust_fun "core::core_arch::aarch64::neon::generated::vbcaxq_u64"]
def core.core_arch.aarch64.neon.generated.vbcaxq_u64
  :
  core.core_arch.arm_shared.neon.uint64x2_t →
    core.core_arch.arm_shared.neon.uint64x2_t →
    core.core_arch.arm_shared.neon.uint64x2_t → Result
    core.core_arch.arm_shared.neon.uint64x2_t :=
  fun a b c ↦ ok ⟨a.lane0 ^^^ (b.lane0 &&& ~~~c.lane0), a.lane1 ^^^ (b.lane1 &&& ~~~c.lane1)⟩

/-- [core::core_arch::aarch64::neon::generated::veor3q_u64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/aarch64/neon/generated.rs', lines 8571:0-8571:76
    Name pattern: [core::core_arch::aarch64::neon::generated::veor3q_u64]
    Visibility: public -/
@[rust_fun "core::core_arch::aarch64::neon::generated::veor3q_u64"]
def core.core_arch.aarch64.neon.generated.veor3q_u64
  :
  core.core_arch.arm_shared.neon.uint64x2_t →
    core.core_arch.arm_shared.neon.uint64x2_t →
    core.core_arch.arm_shared.neon.uint64x2_t → Result
    core.core_arch.arm_shared.neon.uint64x2_t :=
  fun a b c ↦ ok ⟨a.lane0 ^^^ b.lane0 ^^^ c.lane0, a.lane1 ^^^ b.lane1 ^^^ c.lane1⟩

/-- [core::core_arch::aarch64::neon::generated::vrax1q_u64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/aarch64/neon/generated.rs', lines 21122:0-21122:61
    Name pattern: [core::core_arch::aarch64::neon::generated::vrax1q_u64]
    Visibility: public -/
@[rust_fun "core::core_arch::aarch64::neon::generated::vrax1q_u64"]
def core.core_arch.aarch64.neon.generated.vrax1q_u64
  :
  core.core_arch.arm_shared.neon.uint64x2_t →
    core.core_arch.arm_shared.neon.uint64x2_t → Result
    core.core_arch.arm_shared.neon.uint64x2_t :=
  fun a b ↦ ok ⟨a.lane0 ^^^ core.num.U64.rotate_left b.lane0 1#u32,
    a.lane1 ^^^ core.num.U64.rotate_left b.lane1 1#u32⟩

/-- [core::core_arch::aarch64::neon::generated::vxarq_u64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/aarch64/neon/generated.rs', lines 30180:0-30180:77
    Name pattern: [core::core_arch::aarch64::neon::generated::vxarq_u64]
    Visibility: public -/
@[rust_fun "core::core_arch::aarch64::neon::generated::vxarq_u64"]
def core.core_arch.aarch64.neon.generated.vxarq_u64
  (IMM6 : Std.I32) :
  core.core_arch.arm_shared.neon.uint64x2_t →
    core.core_arch.arm_shared.neon.uint64x2_t → Result
    core.core_arch.arm_shared.neon.uint64x2_t :=
  fun a b ↦ ok ⟨⟨(a.lane0 ^^^ b.lane0).bv.rotateRight IMM6.val.toNat⟩,
    ⟨(a.lane1 ^^^ b.lane1).bv.rotateRight IMM6.val.toNat⟩⟩

/-- [core::core_arch::arm_shared::neon::generated::vcombine_u64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/arm_shared/neon/generated.rs', lines 8797:0-8797:63
    Name pattern: [core::core_arch::arm_shared::neon::generated::vcombine_u64]
    Visibility: public -/
@[rust_fun "core::core_arch::arm_shared::neon::generated::vcombine_u64"]
def core.core_arch.arm_shared.neon.generated.vcombine_u64
  :
  core.core_arch.arm_shared.neon.uint64x1_t →
    core.core_arch.arm_shared.neon.uint64x1_t → Result
    core.core_arch.arm_shared.neon.uint64x2_t :=
  fun low high ↦ ok ⟨low.lane0, high.lane0⟩

/-- [core::core_arch::arm_shared::neon::generated::vcreate_u64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/arm_shared/neon/generated.rs', lines 9181:0-9181:40
    Name pattern: [core::core_arch::arm_shared::neon::generated::vcreate_u64]
    Visibility: public -/
@[rust_fun "core::core_arch::arm_shared::neon::generated::vcreate_u64"]
def core.core_arch.arm_shared.neon.generated.vcreate_u64
  : Std.U64 → Result core.core_arch.arm_shared.neon.uint64x1_t :=
  fun a ↦ ok ⟨a⟩

/-- [core::core_arch::arm_shared::neon::generated::vdupq_n_s64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/arm_shared/neon/generated.rs', lines 13923:0-13923:43
    Name pattern: [core::core_arch::arm_shared::neon::generated::vdupq_n_s64]
    Visibility: public -/
@[rust_fun "core::core_arch::arm_shared::neon::generated::vdupq_n_s64"]
def core.core_arch.arm_shared.neon.generated.vdupq_n_s64
  : Std.I64 → Result core.core_arch.arm_shared.neon.int64x2_t :=
  fun a ↦ ok ⟨a, a⟩

/-- [core::core_arch::arm_shared::neon::generated::vdupq_n_u64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/arm_shared/neon/generated.rs', lines 14007:0-14007:44
    Name pattern: [core::core_arch::arm_shared::neon::generated::vdupq_n_u64]
    Visibility: public -/
@[rust_fun "core::core_arch::arm_shared::neon::generated::vdupq_n_u64"]
def core.core_arch.arm_shared.neon.generated.vdupq_n_u64
  : Std.U64 → Result core.core_arch.arm_shared.neon.uint64x2_t :=
  fun a ↦ ok ⟨a, a⟩

/-- [core::core_arch::arm_shared::neon::generated::veorq_u64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/arm_shared/neon/generated.rs', lines 14717:0-14717:60
    Name pattern: [core::core_arch::arm_shared::neon::generated::veorq_u64]
    Visibility: public -/
@[rust_fun "core::core_arch::arm_shared::neon::generated::veorq_u64"]
def core.core_arch.arm_shared.neon.generated.veorq_u64
  :
  core.core_arch.arm_shared.neon.uint64x2_t →
    core.core_arch.arm_shared.neon.uint64x2_t → Result
    core.core_arch.arm_shared.neon.uint64x2_t :=
  fun a b ↦ ok ⟨a.lane0 ^^^ b.lane0, a.lane1 ^^^ b.lane1⟩

/-- [core::core_arch::arm_shared::neon::generated::vgetq_lane_u64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/arm_shared/neon/generated.rs', lines 18397:0-18397:60
    Name pattern: [core::core_arch::arm_shared::neon::generated::vgetq_lane_u64]
    Visibility: public -/
@[rust_fun "core::core_arch::arm_shared::neon::generated::vgetq_lane_u64"]
def core.core_arch.arm_shared.neon.generated.vgetq_lane_u64
  (IMM5 : Std.I32) :
  core.core_arch.arm_shared.neon.uint64x2_t → Result Std.U64 :=
  fun a ↦ ok (if IMM5.val = 0 then a.lane0 else a.lane1)

/-- USHL on one lane: a shift left by the signed low byte of `n`, right if it is negative. -/
def ushl (x : Std.U64) (n : Std.I64) : Std.U64 :=
  let s := (n.bv.setWidth 8).toInt
  if 0 ≤ s then ⟨x.bv <<< s.toNat⟩ else ⟨x.bv >>> (-s).toNat⟩

/-- [core::core_arch::arm_shared::neon::generated::vshlq_u64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/arm_shared/neon/generated.rs', lines 60339:0-60339:59
    Name pattern: [core::core_arch::arm_shared::neon::generated::vshlq_u64]
    Visibility: public -/
@[rust_fun "core::core_arch::arm_shared::neon::generated::vshlq_u64"]
def core.core_arch.arm_shared.neon.generated.vshlq_u64
  :
  core.core_arch.arm_shared.neon.uint64x2_t →
    core.core_arch.arm_shared.neon.int64x2_t → Result
    core.core_arch.arm_shared.neon.uint64x2_t :=
  fun a b ↦ ok ⟨ushl a.lane0 b.lane0, ushl a.lane1 b.lane1⟩

/-- [core::core_arch::arm_shared::neon::{impl core::clone::Clone for core::core_arch::arm_shared::neon::uint64x2_t}::clone]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/macros.rs', lines 102:23-102:28; this code is generated from a macro invocation at: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/arm_shared/neon/mod.rs', lines 57:0-110:1
    Name pattern: [core::core_arch::arm_shared::neon::{core::clone::Clone<core::core_arch::arm_shared::neon::uint64x2_t>}::clone]
    Visibility: public -/
@[rust_fun
  "core::core_arch::arm_shared::neon::{core::clone::Clone<core::core_arch::arm_shared::neon::uint64x2_t>}::clone"]
def core.core_arch.arm_shared.neon.uint64x2_t.Insts.CoreCloneClone.clone
  :
  core.core_arch.arm_shared.neon.uint64x2_t → Result
    core.core_arch.arm_shared.neon.uint64x2_t :=
  fun a ↦ ok a

instance : Inhabited dispatch.Engine := ⟨dispatch.Kind.Scalar⟩

/-- The engine that `Engine::detect` finds. -/
opaque dispatch.detected : dispatch.Engine

/-- [libxmss::dispatch::{libxmss::dispatch::Engine}::detect]:
    Source: 'crates/xmss/src/dispatch.rs', lines 32:4-46:5
    Visibility: public -/
def dispatch.Engine.detect : Result dispatch.Engine := ok dispatch.detected

/-- [libxmss::parallel::roots]:
    Source: 'crates/xmss/src/parallel.rs', lines 47:0-69:1
    Visibility: public -/
opaque parallel.roots
  :
  dispatch.Engine → Std.Usize → Array Std.U8 20#usize → Array Std.U8
    32#usize → Std.U32 → Std.U32 → Std.U32 → Result (alloc.vec.Vec
    (Array Std.U8 20#usize))

/-- [libxmss::parallel::search]:
    Source: 'crates/xmss/src/parallel.rs', lines 18:0-44:1
    Visibility: public -/
opaque parallel.search
  :
  dispatch.Engine → Std.Usize → Array Std.U64 17#usize → lanes.Counter →
    Std.U64 → Result Std.U64

/-- [libxmss::parallel::vrf_nodes] -/
opaque parallel.vrf_nodes
  :
  dispatch.Engine → Std.Usize → vrf.Tree → Std.U32 → Std.U64 →
    Std.U64 → Result (alloc.vec.Vec (Array Std.U8 40#usize))

/-- [libxmss::wipe::wipe] -/
def wipe.wipe (_secret : Array Std.U8 32#usize) : Result (Array Std.U8 32#usize) :=
  ok (Array.repeat 32#usize 0#u8)

/-- [libxmss::wipe::wipe_stack] -/
def wipe.wipe_stack : Result Unit :=
  ok ()
