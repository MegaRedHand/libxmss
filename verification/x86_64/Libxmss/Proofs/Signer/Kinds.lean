import Libxmss.Proofs.Lanes.Avx

/-! # The kinds of engine of this architecture

`Engine.cases` says that every engine is the generic code over some lawful kernel. It is all that
the other files know about the kinds: only this file changes with the architecture. -/

-- Intel's type names start with underscores, which Lean takes for internal names.
set_option linter.internalConstructors false

open Aeneas Aeneas.Std Result

namespace libxmss.Proofs

/-- The lemmas about the lanes read registers out of lists, so they need some register. -/
instance avx2Inhabited : Inhabited core.core_arch.x86.__m256i := ⟨⟨fun _ ↦ 0#u64⟩⟩

instance avx512Inhabited : Inhabited core.core_arch.x86.__m512i := ⟨⟨fun _ ↦ 0#u64⟩⟩

/-- The check at the start of `Engine::verify` lets from 1 to `width` claims pass. -/
theorem not_refused {k : dispatch.Engine} {claims : Slice lanes.Claim} {w : Std.Usize}
    (hw : dispatch.Engine.width k = ok w) (h0 : 0 < claims.length) (h : claims.length ≤ w.val)
    (x : Result (Array Bool 8#usize)) :
    (do
      let b ← core.slice.Slice.is_empty claims
      if b then ok (Array.repeat 8#usize false)
      else do
        let i1 ← dispatch.Engine.width k
        if Slice.len claims > i1 then ok (Array.repeat 8#usize false) else x) = x := by
  have h1 : ¬ Slice.len claims > w := by scalar_tac
  simp only [core.slice.Slice.is_empty, bind_ok, hw, ite_eq_right h1]
  exact ite_eq_right (by simpa using Nat.ne_of_gt h0)

/-- `k` is the generic code over the kernel `L`. -/
structure Runs {S : Type} (k : dispatch.Engine) (L : kernels.Lane S) (K : Lawful L) : Prop where
  width : dispatch.Engine.width k ⦃ w => w.val = K.width ⦄
  subtree : ∀ p seed first height t,
    dispatch.Engine.subtree k p seed first height t = lanes.subtree L p seed first height t
  search : ∀ block r «from» «to»,
    dispatch.Engine.search k block r «from» «to» = lanes.search L block r «from» «to»
  «open» : ∀ p seed e x, dispatch.Engine.open k p seed e x = lanes.open L p seed e x
  /-- `M` is the kernel for a claim on its own. -/
  verify : ∃ (T : Type) (_ : Inhabited T) (M : kernels.Lane T) (_ : Lawful M), ∀ claims w,
    dispatch.Engine.width k = ok w → 0 < claims.length → claims.length ≤ w.val →
      dispatch.Engine.verify k claims = lanes.verify L M claims

/-- Every engine is the generic code over a lawful kernel. -/
theorem Engine.cases (k : dispatch.Engine) :
    ∃ (S : Type) (_ : Inhabited S) (L : kernels.Lane S) (K : Lawful L), Runs k L K := by
  cases k with
  | Scalar =>
    exact ⟨_, inferInstance, _, scalarLawful, by
      simpa [dispatch.Engine.width, U64.Insts.LibxmssKernelsLane.WIDTH] using scalarLawful.WIDTH,
      fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
      fun _ _ _ _ ↦ rfl,
      _, inferInstance, _, scalarLawful, fun _ _ hw h0 h ↦ not_refused hw h0 h _⟩
  | Avx2 =>
    exact ⟨_, inferInstance, _, avx2Lawful, by
      simpa [dispatch.Engine.width,
        core.core_arch.x86.__m256i.Insts.LibxmssKernelsLane.WIDTH] using
        avx2Lawful.WIDTH,
      fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
      fun _ _ _ _ ↦ rfl,
      _, inferInstance, _, scalarLawful, fun _ _ hw h0 h ↦ not_refused hw h0 h _⟩
  | Avx512 =>
    exact ⟨_, inferInstance, _, avx512Lawful, by
      simpa [dispatch.Engine.width,
        core.core_arch.x86.__m512i.Insts.LibxmssKernelsLane.WIDTH] using
        avx512Lawful.WIDTH,
      fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
      fun _ _ _ _ ↦ rfl,
      _, inferInstance, _, avx512Lawful, fun _ _ hw h0 h ↦ not_refused hw h0 h _⟩

end libxmss.Proofs
