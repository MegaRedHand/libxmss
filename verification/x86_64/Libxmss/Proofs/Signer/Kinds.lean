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

/-- The same check of `Engine::vrf_verify`. -/
theorem vrf_not_refused {k : dispatch.Engine} {claims : Slice vrf_lanes.Claim} {w : Std.Usize}
    (hw : dispatch.Engine.width k = ok w) (h0 : 0 < claims.length) (h : claims.length ≤ w.val)
    (x : Result (Array Bool 8#usize)) :
    (do
      let b ← core.slice.Slice.is_empty claims
      if b then ok (Array.repeat 8#usize false)
      else do
        let i ← dispatch.Engine.width k
        if i < Slice.len claims then ok (Array.repeat 8#usize false) else x) = x := by
  have h1 : ¬ w < Slice.len claims := by scalar_tac
  simp only [core.slice.Slice.is_empty, bind_ok, hw, ite_eq_right h1]
  exact ite_eq_right (by simpa using Nat.ne_of_gt h0)

theorem width_of {k : dispatch.Engine} {w : Std.Usize} {n : ℕ} (hw : dispatch.Engine.width k = ok w)
    (h : dispatch.Engine.width k ⦃ v => v.val = n ⦄) : w.val = n := by
  rwa [hw, WP.spec_ok] at h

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
  vrf_roots : ∀ seed first, dispatch.Engine.vrf_roots k seed first = vrf_lanes.roots L seed first
  vrf_pairs : ∀ below, dispatch.Engine.vrf_pairs k below = vrf_lanes.pairs L below
  /-- `M` is the kernel for the secrets, which depend on each other. -/
  vrf_leaves : ∃ (T : Type) (_ : Inhabited T) (M : kernels.Lane T) (_ : Lawful M),
    ∀ seed batch skip count wanted, dispatch.Engine.vrf_leaves k seed batch skip count wanted =
      vrf_lanes.leaf_run L M seed batch skip count wanted
  /-- `M` is a kernel wide enough for the claims. -/
  vrf_verify : ∀ claims w, dispatch.Engine.width k = ok w → 0 < claims.length →
    claims.length ≤ w.val → ∃ (T : Type) (_ : Inhabited T) (M : kernels.Lane T) (K' : Lawful M),
      claims.length ≤ K'.width ∧ dispatch.Engine.vrf_verify k claims = vrf_lanes.verify M claims

/-- Every engine is the generic code over a lawful kernel. -/
theorem Engine.cases (k : dispatch.Engine) :
    ∃ (S : Type) (_ : Inhabited S) (L : kernels.Lane S) (K : Lawful L), Runs k L K := by
  cases k with
  | Scalar =>
    have hW : dispatch.Engine.width .Scalar ⦃ w => w.val = scalarLawful.width ⦄ := by
      simpa [dispatch.Engine.width, U64.Insts.LibxmssKernelsLane.WIDTH] using scalarLawful.WIDTH
    refine ⟨_, inferInstance, _, scalarLawful, hW, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
      fun _ _ _ _ ↦ rfl, ⟨_, inferInstance, _, scalarLawful, fun _ _ hw h0 h ↦ not_refused hw h0 h _⟩,
      fun _ _ ↦ rfl, fun _ ↦ rfl, ⟨_, inferInstance, _, scalarLawful, fun _ _ _ _ _ ↦ rfl⟩, ?_⟩
    intro claims w hw h0 h
    refine ⟨_, inferInstance, _, scalarLawful, width_of hw hW ▸ h, (vrf_not_refused hw h0 h _).trans ?_⟩
    rfl
  | Avx2 =>
    have hW : dispatch.Engine.width .Avx2 ⦃ w => w.val = avx2Lawful.width ⦄ := by
      simpa [dispatch.Engine.width,
        core.core_arch.x86.__m256i.Insts.LibxmssKernelsLane.WIDTH] using
        avx2Lawful.WIDTH
    refine ⟨_, inferInstance, _, avx2Lawful, hW, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
      fun _ _ _ _ ↦ rfl, ⟨_, inferInstance, _, scalarLawful, fun _ _ hw h0 h ↦ not_refused hw h0 h _⟩,
      fun _ _ ↦ rfl, fun _ ↦ rfl, ⟨_, inferInstance, _, scalarLawful, fun _ _ _ _ _ ↦ rfl⟩, ?_⟩
    intro claims w hw h0 h
    by_cases h1 : Slice.len claims = 1#usize
    · refine ⟨_, inferInstance, _, scalarLawful, ?_, (vrf_not_refused hw h0 h _).trans ?_⟩
      · have : claims.length = 1 := by scalar_tac
        exact this.le
      · exact ite_eq_left h1
    · refine ⟨_, inferInstance, _, avx2Lawful, width_of hw hW ▸ h, (vrf_not_refused hw h0 h _).trans ?_⟩
      exact ite_eq_right h1
  | Avx512 =>
    have hW : dispatch.Engine.width .Avx512 ⦃ w => w.val = avx512Lawful.width ⦄ := by
      simpa [dispatch.Engine.width,
        core.core_arch.x86.__m512i.Insts.LibxmssKernelsLane.WIDTH] using
        avx512Lawful.WIDTH
    refine ⟨_, inferInstance, _, avx512Lawful, hW, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
      fun _ _ _ _ ↦ rfl, ⟨_, inferInstance, _, avx512Lawful, fun _ _ hw h0 h ↦ not_refused hw h0 h _⟩,
      fun _ _ ↦ rfl, fun _ ↦ rfl, ⟨_, inferInstance, _, avx512Lawful, fun _ _ _ _ _ ↦ rfl⟩, ?_⟩
    intro claims w hw h0 h
    refine ⟨_, inferInstance, _, avx512Lawful, width_of hw hW ▸ h, (vrf_not_refused hw h0 h _).trans ?_⟩
    exact ite_self _

end libxmss.Proofs
