module
public import Aeneas
public import Libxmss.Code.Lanes64
public import Libxmss.Code.Types

/-! The functions that Aeneas does not translate. Written by hand: part of what is trusted.

* The x86-64 instructions, from Intel's definitions. What they compute is in `Lanes64.lean`; the ones
  that only move lanes are here. `make instructions` compares them with a CPU, and `make kraken-crosscheck`
  proves that the ones that Kraken has are Kraken's.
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

/-- The bits of a signed lane. -/
def unsigned (x : Std.I64) : Std.U64 := ⟨x.bv⟩

/-- The lanes of a register, as `Lanes64` has them. -/
def toLanes64 {n : ℕ} (a : Fin n → Std.U64) : Lanes64.Reg n := fun k ↦ (a k).bv

/-- The lanes that `Lanes64` computes, as a register has them. -/
def ofLanes64 {n : ℕ} (a : Lanes64.Reg n) : Fin n → Std.U64 := fun k ↦ ⟨a k⟩

/-- [core::core_arch::x86::avx::_mm256_set_epi64x]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx.rs', lines 2578:0-2578:73
    Name pattern: [core::core_arch::x86::avx::_mm256_set_epi64x]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx::_mm256_set_epi64x"]
def core.core_arch.x86.avx._mm256_set_epi64x
  :
  Std.I64 → Std.I64 → Std.I64 → Std.I64 → Result
    core.core_arch.x86.__m256i :=
  fun d c b a ↦ ok ⟨![unsigned a, unsigned b, unsigned c, unsigned d]⟩

/-- [core::core_arch::x86::avx::_mm256_set1_epi64x]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx.rs', lines 2822:0-2822:50
    Name pattern: [core::core_arch::x86::avx::_mm256_set1_epi64x]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx::_mm256_set1_epi64x"]
def core.core_arch.x86.avx._mm256_set1_epi64x
  : Std.I64 → Result core.core_arch.x86.__m256i :=
  fun a ↦ ok ⟨fun _ ↦ unsigned a⟩

/-- [core::core_arch::x86::avx2::_mm256_add_epi64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx2.rs', lines 83:0-83:64
    Name pattern: [core::core_arch::x86::avx2::_mm256_add_epi64]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx2::_mm256_add_epi64"]
def core.core_arch.x86.avx2._mm256_add_epi64
  :
  core.core_arch.x86.__m256i → core.core_arch.x86.__m256i → Result
    core.core_arch.x86.__m256i :=
  fun a b ↦ ok ⟨ofLanes64 (Lanes64.add (toLanes64 a.lane) (toLanes64 b.lane))⟩

/-- [core::core_arch::x86::avx2::_mm256_andnot_si256]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx2.rs', lines 276:0-276:67
    Name pattern: [core::core_arch::x86::avx2::_mm256_andnot_si256]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx2::_mm256_andnot_si256"]
def core.core_arch.x86.avx2._mm256_andnot_si256
  :
  core.core_arch.x86.__m256i → core.core_arch.x86.__m256i → Result
    core.core_arch.x86.__m256i :=
  fun a b ↦ ok ⟨ofLanes64 (Lanes64.andnot (toLanes64 a.lane) (toLanes64 b.lane))⟩

/-- [core::core_arch::x86::avx2::_mm256_or_si256]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx2.rs', lines 2290:0-2290:63
    Name pattern: [core::core_arch::x86::avx2::_mm256_or_si256]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx2::_mm256_or_si256"]
def core.core_arch.x86.avx2._mm256_or_si256
  :
  core.core_arch.x86.__m256i → core.core_arch.x86.__m256i → Result
    core.core_arch.x86.__m256i :=
  fun a b ↦ ok ⟨ofLanes64 (Lanes64.or (toLanes64 a.lane) (toLanes64 b.lane))⟩

/-- [core::core_arch::x86::avx2::_mm256_sll_epi64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx2.rs', lines 2697:0-2697:62
    Name pattern: [core::core_arch::x86::avx2::_mm256_sll_epi64]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx2::_mm256_sll_epi64"]
def core.core_arch.x86.avx2._mm256_sll_epi64
  :
  core.core_arch.x86.__m256i → core.core_arch.x86.__m128i → Result
    core.core_arch.x86.__m256i :=
  fun a n ↦ ok ⟨ofLanes64 (Lanes64.sllBy (toLanes64 a.lane) (toLanes64 n.lane))⟩

/-- [core::core_arch::x86::avx2::_mm256_slli_epi64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx2.rs', lines 2753:0-2753:70
    Name pattern: [core::core_arch::x86::avx2::_mm256_slli_epi64]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx2::_mm256_slli_epi64"]
def core.core_arch.x86.avx2._mm256_slli_epi64
  (IMM8 : Std.I32) :
  core.core_arch.x86.__m256i → Result core.core_arch.x86.__m256i :=
  fun a ↦ ok ⟨ofLanes64 (Lanes64.sll (toLanes64 a.lane) (Lanes64.imm8 IMM8.bv))⟩

/-- [core::core_arch::x86::avx2::_mm256_srl_epi64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx2.rs', lines 3080:0-3080:62
    Name pattern: [core::core_arch::x86::avx2::_mm256_srl_epi64]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx2::_mm256_srl_epi64"]
def core.core_arch.x86.avx2._mm256_srl_epi64
  :
  core.core_arch.x86.__m256i → core.core_arch.x86.__m128i → Result
    core.core_arch.x86.__m256i :=
  fun a n ↦ ok ⟨ofLanes64 (Lanes64.srlBy (toLanes64 a.lane) (toLanes64 n.lane))⟩

/-- [core::core_arch::x86::avx2::_mm256_srli_epi64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx2.rs', lines 3136:0-3136:70
    Name pattern: [core::core_arch::x86::avx2::_mm256_srli_epi64]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx2::_mm256_srli_epi64"]
def core.core_arch.x86.avx2._mm256_srli_epi64
  (IMM8 : Std.I32) :
  core.core_arch.x86.__m256i → Result core.core_arch.x86.__m256i :=
  fun a ↦ ok ⟨ofLanes64 (Lanes64.srl (toLanes64 a.lane) (Lanes64.imm8 IMM8.bv))⟩

/-- [core::core_arch::x86::avx2::_mm256_xor_si256]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx2.rs', lines 3698:0-3698:64
    Name pattern: [core::core_arch::x86::avx2::_mm256_xor_si256]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx2::_mm256_xor_si256"]
def core.core_arch.x86.avx2._mm256_xor_si256
  :
  core.core_arch.x86.__m256i → core.core_arch.x86.__m256i → Result
    core.core_arch.x86.__m256i :=
  fun a b ↦ ok ⟨ofLanes64 (Lanes64.xor (toLanes64 a.lane) (toLanes64 b.lane))⟩

/-- [core::core_arch::x86::avx512f::_mm512_ternarylogic_epi64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx512f.rs', lines 7124:0-7124:96
    Name pattern: [core::core_arch::x86::avx512f::_mm512_ternarylogic_epi64]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx512f::_mm512_ternarylogic_epi64"]
def core.core_arch.x86.avx512f._mm512_ternarylogic_epi64
  (IMM8 : Std.I32) :
  core.core_arch.x86.__m512i → core.core_arch.x86.__m512i →
    core.core_arch.x86.__m512i → Result core.core_arch.x86.__m512i :=
  fun a b c ↦
    ok ⟨ofLanes64 (Lanes64.ternary (Lanes64.imm8 IMM8.bv) (toLanes64 a.lane) (toLanes64 b.lane)
      (toLanes64 c.lane))⟩

/-- [core::core_arch::x86::avx512f::_mm512_set_epi64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx512f.rs', lines 17059:0-17068:12
    Name pattern: [core::core_arch::x86::avx512f::_mm512_set_epi64]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx512f::_mm512_set_epi64"]
def core.core_arch.x86.avx512f._mm512_set_epi64
  :
  Std.I64 → Std.I64 → Std.I64 → Std.I64 → Std.I64 → Std.I64 →
    Std.I64 → Std.I64 → Result core.core_arch.x86.__m512i :=
  fun h g f e d c b a ↦ ok ⟨![unsigned a, unsigned b, unsigned c, unsigned d,
    unsigned e, unsigned f, unsigned g, unsigned h]⟩

/-- [core::core_arch::x86::avx512f::_mm512_rol_epi64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx512f.rs', lines 19873:0-19873:69
    Name pattern: [core::core_arch::x86::avx512f::_mm512_rol_epi64]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx512f::_mm512_rol_epi64"]
def core.core_arch.x86.avx512f._mm512_rol_epi64
  (IMM8 : Std.I32) :
  core.core_arch.x86.__m512i → Result core.core_arch.x86.__m512i :=
  fun a ↦ ok ⟨ofLanes64 (Lanes64.rol (toLanes64 a.lane) (Lanes64.imm8 IMM8.bv))⟩

/-- [core::core_arch::x86::avx512f::_mm512_ror_epi64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx512f.rs', lines 20007:0-20007:69
    Name pattern: [core::core_arch::x86::avx512f::_mm512_ror_epi64]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx512f::_mm512_ror_epi64"]
def core.core_arch.x86.avx512f._mm512_ror_epi64
  (IMM8 : Std.I32) :
  core.core_arch.x86.__m512i → Result core.core_arch.x86.__m512i :=
  fun a ↦ ok ⟨ofLanes64 (Lanes64.ror (toLanes64 a.lane) (Lanes64.imm8 IMM8.bv))⟩

/-- [core::core_arch::x86::avx512f::_mm512_sll_epi64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx512f.rs', lines 20961:0-20961:62
    Name pattern: [core::core_arch::x86::avx512f::_mm512_sll_epi64]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx512f::_mm512_sll_epi64"]
def core.core_arch.x86.avx512f._mm512_sll_epi64
  :
  core.core_arch.x86.__m512i → core.core_arch.x86.__m128i → Result
    core.core_arch.x86.__m512i :=
  fun a n ↦ ok ⟨ofLanes64 (Lanes64.sllBy (toLanes64 a.lane) (toLanes64 n.lane))⟩

/-- [core::core_arch::x86::avx512f::_mm512_srl_epi64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx512f.rs', lines 21056:0-21056:62
    Name pattern: [core::core_arch::x86::avx512f::_mm512_srl_epi64]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx512f::_mm512_srl_epi64"]
def core.core_arch.x86.avx512f._mm512_srl_epi64
  :
  core.core_arch.x86.__m512i → core.core_arch.x86.__m128i → Result
    core.core_arch.x86.__m512i :=
  fun a n ↦ ok ⟨ofLanes64 (Lanes64.srlBy (toLanes64 a.lane) (toLanes64 n.lane))⟩

/-- [core::core_arch::x86::avx512f::_mm512_extracti64x4_epi64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx512f.rs', lines 25822:0-25822:78
    Name pattern: [core::core_arch::x86::avx512f::_mm512_extracti64x4_epi64]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx512f::_mm512_extracti64x4_epi64"]
def core.core_arch.x86.avx512f._mm512_extracti64x4_epi64
  (IMM1 : Std.I32) :
  core.core_arch.x86.__m512i → Result core.core_arch.x86.__m256i :=
  fun a ↦ ok ⟨fun k ↦ a.lane (Fin.ofNat 8 (4 * (Lanes64.imm8 IMM1.bv % 2) + k.val))⟩

/-- [core::core_arch::x86::avx512f::_mm512_castsi512_si256]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx512f.rs', lines 28001:0-28001:58
    Name pattern: [core::core_arch::x86::avx512f::_mm512_castsi512_si256]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx512f::_mm512_castsi512_si256"]
def core.core_arch.x86.avx512f._mm512_castsi512_si256
  : core.core_arch.x86.__m512i → Result core.core_arch.x86.__m256i :=
  fun a ↦ ok ⟨fun k ↦ a.lane (Fin.ofNat 8 k.val)⟩

/-- [core::core_arch::x86::avx512f::_mm512_xor_si512]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx512f.rs', lines 30051:0-30051:64
    Name pattern: [core::core_arch::x86::avx512f::_mm512_xor_si512]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx512f::_mm512_xor_si512"]
def core.core_arch.x86.avx512f._mm512_xor_si512
  :
  core.core_arch.x86.__m512i → core.core_arch.x86.__m512i → Result
    core.core_arch.x86.__m512i :=
  fun a b ↦ ok ⟨ofLanes64 (Lanes64.xor (toLanes64 a.lane) (toLanes64 b.lane))⟩

/-- [core::core_arch::x86::avx512f::_mm512_set1_epi64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/avx512f.rs', lines 31302:0-31302:49
    Name pattern: [core::core_arch::x86::avx512f::_mm512_set1_epi64]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::avx512f::_mm512_set1_epi64"]
def core.core_arch.x86.avx512f._mm512_set1_epi64
  : Std.I64 → Result core.core_arch.x86.__m512i :=
  fun a ↦ ok ⟨fun _ ↦ unsigned a⟩

/-- [core::core_arch::x86::{impl core::clone::Clone for core::core_arch::x86::__m256i}::clone]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/macros.rs', lines 102:23-102:28; this code is generated from a macro invocation at: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/mod.rs', lines 81:0-358:1
    Name pattern: [core::core_arch::x86::{core::clone::Clone<core::core_arch::x86::__m256i>}::clone]
    Visibility: public -/
@[rust_fun
  "core::core_arch::x86::{core::clone::Clone<core::core_arch::x86::__m256i>}::clone"]
def core.core_arch.x86.__m256i.Insts.CoreCloneClone.clone
  : core.core_arch.x86.__m256i → Result core.core_arch.x86.__m256i :=
  fun a ↦ ok a

/-- [core::core_arch::x86::{impl core::clone::Clone for core::core_arch::x86::__m512i}::clone]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/macros.rs', lines 102:23-102:28; this code is generated from a macro invocation at: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/mod.rs', lines 360:0-435:1
    Name pattern: [core::core_arch::x86::{core::clone::Clone<core::core_arch::x86::__m512i>}::clone]
    Visibility: public -/
@[rust_fun
  "core::core_arch::x86::{core::clone::Clone<core::core_arch::x86::__m512i>}::clone"]
def core.core_arch.x86.__m512i.Insts.CoreCloneClone.clone
  : core.core_arch.x86.__m512i → Result core.core_arch.x86.__m512i :=
  fun a ↦ ok a

/-- [core::core_arch::x86::sse2::_mm_cvtsi32_si128]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86/sse2.rs', lines 1057:0-1057:49
    Name pattern: [core::core_arch::x86::sse2::_mm_cvtsi32_si128]
    Visibility: public -/
@[rust_fun "core::core_arch::x86::sse2::_mm_cvtsi32_si128"]
def core.core_arch.x86.sse2._mm_cvtsi32_si128
  : Std.I32 → Result core.core_arch.x86.__m128i :=
  fun a ↦ ok ⟨ofLanes64 (Lanes64.movd a.bv)⟩

/-- [core::core_arch::x86_64::avx::_mm256_extract_epi64]:
    Source: '/rustc/library/core/src/../../stdarch/crates/core_arch/src/x86_64/avx.rs', lines 42:0-42:70
    Name pattern: [core::core_arch::x86_64::avx::_mm256_extract_epi64]
    Visibility: public -/
@[rust_fun "core::core_arch::x86_64::avx::_mm256_extract_epi64"]
def core.core_arch.x86_64.avx._mm256_extract_epi64
  (INDEX : Std.I32) : core.core_arch.x86.__m256i → Result Std.I64 :=
  fun a ↦ ok ⟨(a.lane (Fin.ofNat 4 INDEX.val.toNat)).bv⟩

instance : Inhabited dispatch.Engine := ⟨dispatch.Kind.Scalar⟩

/-- The engine that `Engine::detect` finds. -/
opaque dispatch.detected : dispatch.Engine

/-- [libxmss::dispatch::{libxmss::dispatch::Engine}::detect]:
    Source: 'crates/xmss/src/dispatch.rs', lines 51:4-65:5
    Visibility: public -/
def dispatch.Engine.detect : Result dispatch.Engine := ok dispatch.detected

/-- [libxmss::parallel::search]:
    Source: 'crates/xmss/src/parallel.rs', lines 18:0-44:1
    Visibility: public -/
opaque parallel.search
  :
  dispatch.Engine → Std.Usize → Array Std.U64 17#usize → lanes.Counter
    → Std.U64 → Result Std.U64

/-- [libxmss::parallel::roots]:
    Source: 'crates/xmss/src/parallel.rs', lines 47:0-69:1
    Visibility: public -/
opaque parallel.roots
  :
  dispatch.Engine → Std.Usize → Array Std.U8 20#usize → Array Std.U8
    32#usize → Std.U32 → Std.U32 → Std.U32 → Result (alloc.vec.Vec
    (Array Std.U8 20#usize))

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
