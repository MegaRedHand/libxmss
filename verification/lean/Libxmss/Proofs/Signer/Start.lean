import Libxmss.Proofs.Signer.Root

/-! # Starting a key generation, or going on with one -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

open Keygen (node nodes cached.spec key_values.spec)

/-- Hash values in a Rust vector. -/
abbrev Hashes := alloc.vec.Vec (Array Std.U8 20#usize)

/-- What the theorems assume of `parallel::roots`: it gives the nodes that one thread gives. Only
for the arguments of `Keygen::advance`: more than one thread, the engine of this computer, and nodes of
a level that a key keeps. The bound with 8 is that of `Engine.subtree.spec`: the lanes may count
past the last leaf index. -/
def ParallelRoots : Prop :=
  ∀ (n : Std.Usize) (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize)
    (height «from» «to» : Std.U32), 1 < n.val → height.val ≤ 10 → «from».val ≤ «to».val →
    «to».val ≤ 2 ^ 22 → «to».val * 2 ^ height.val ≤ 2 ^ 32 →
    (∀ j < «to».val, j * 2 ^ height.val + 8 ≤ 2 ^ 32) →
    parallel.roots dispatch.detected n p seed height «from» «to» ⦃ r =>
      level r = nodes (bytes p.val) (bytes seed.val) height.val «from».val («to».val - «from».val) ⦄

/-- The nodes made so far are the first ones of the level that the key keeps. -/
structure KeygenHolds (g : signer.Keygen) (seed : Array Std.U8 32#usize) (b : Std.U32) : Prop where
  seed_eq : g.seed = seed
  b_eq : g.b = b
  b_le : b.val ≤ 32
  values : scheme.key_values seed b = ok (g.p, g.prf)
  count : g.nodes.val.length ≤ 2 ^ (b.val - min 10 b.val)
  nodes : level g.nodes =
    Keygen.nodes (bytes g.p.val) (bytes seed.val) (min 10 b.val) 0 g.nodes.val.length

/-- `!=` on byte arrays compares the specification's byte strings. -/
theorem array_ne.spec {n : Std.Usize} (a b : Array Std.U8 n) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b
      ⦃ r => r = !(bytes a.val == bytes b.val) ⦄ := by
  rw [core.array.equality.PartialEqArray.ne]
  refine WP.spec_bind (SignVerify.array_eq.spec a b) fun r hr ↦ (WP.spec_ok _).2 ?_
  rw [← hr]
  cases r <;> rfl

/-- The first node, if there is one, is that of the key. `Keygen::new` checks no other. -/
def FirstRight (seed : Array Std.U8 32#usize) (b : Std.U32) (l : Hashes) : Prop :=
  ∀ x p prf, l.val[0]? = some x → scheme.key_values seed b = ok (p, prf) →
    bytes x.val = node (bytes p.val) (bytes seed.val) (min 10 b.val) 0

/-- `Keygen::new` takes any nodes, and gives `none` exactly if `b` is above 32, or there are more
nodes than the key has, or the first is not of the key. -/
theorem Keygen.new.spec (seed : Array Std.U8 32#usize) (b : Std.U32) (l : Hashes) :
    signer.Keygen.new seed b l ⦃ o =>
      (o = none ↔ ¬ (b.val ≤ 32 ∧ l.val.length ≤ 2 ^ (b.val - min 10 b.val) ∧
        FirstRight seed b l)) ∧
      ∀ g, o = some g → g.seed = seed ∧ g.b = b ∧ g.nodes = l ∧
        scheme.key_values seed b = ok (g.p, g.prf) ⦄ := by
  rw [signer.Keygen.new, signer.Keygen.start, tree.HEIGHT]
  by_cases hb : b.val ≤ 32
  swap
  · have hgt : b > 32#u32 := by scalar_tac
    rw [ite_eq_left hgt, WP.spec_ok]
    exact ⟨by simp [hb], by simp⟩
  have hgt : ¬ b > 32#u32 := by scalar_tac
  simp only [ite_eq_right hgt]
  refine WP.spec_bind (cached.spec b) fun c hc ↦ ?_
  refine WP.spec_bind (U32.sub_spec (by omega)) fun d hd ↦ ?_
  have hd : d.val = b.val - min 10 b.val := by omega
  refine WP.spec_bind (shift_one_usize.spec d (by omega)) fun n hn ↦ ?_
  rw [hd] at hn
  by_cases hle : alloc.vec.Vec.len l > n
  · have : ¬ l.val.length ≤ 2 ^ (b.val - min 10 b.val) := by rw [← hn]; scalar_tac
    rw [ite_eq_left hle, WP.spec_ok]
    exact ⟨by simp only [this, false_and, and_false, not_false_eq_true], by simp⟩
  have hlen : l.val.length ≤ 2 ^ (b.val - min 10 b.val) := by rw [← hn]; scalar_tac
  rw [ite_eq_right hle]
  obtain ⟨⟨p, prf⟩, hv, -⟩ := exists_ok (key_values.spec seed b hb)
  simp only [hv, bind_ok, alloc.vec.Vec.is_empty]
  have done (h : FirstRight seed b l) :
      ((some ⟨seed, b, p, prf, l⟩ : Option signer.Keygen) = none ↔ ¬ (b.val ≤ 32 ∧
        l.val.length ≤ 2 ^ (b.val - min 10 b.val) ∧ FirstRight seed b l)) ∧
      ∀ g, some (⟨seed, b, p, prf, l⟩ : signer.Keygen) = some g → g.seed = seed ∧ g.b = b ∧
        g.nodes = l ∧ (ok (p, prf) : Result _) = ok (g.p, g.prf) := by
    refine ⟨⟨fun h ↦ by (cases h), fun h' ↦ absurd ⟨hb, hlen, h⟩ h'⟩, ?_⟩
    rintro g ⟨⟩
    exact ⟨rfl, rfl, rfl, rfl⟩
  change (if decide (l.val.length = 0) = true then _ else _) ⦃ _ ⦄
  by_cases h0 : l.val.length = 0
  · rw [ite_eq_left (by simpa using h0), WP.spec_ok]
    refine done fun x _ _ hx ↦ ?_
    rw [List.length_eq_zero_iff.1 h0] at hx
    cases hx
  rw [ite_eq_right (by simpa using h0)]
  simp only [dispatch.Engine.detect, bind_ok]
  obtain ⟨-, h1⟩ := node_bounds hb (Nat.two_pow_pos _)
  refine WP.spec_bind (root.spec _ p seed c 0#u32 (by omega) (by rw [hc]; simp)
    (by rw [hc]; simpa using h1)) fun a ha ↦ ?_
  have ha : bytes a.val = node (bytes p.val) (bytes seed.val) (min 10 b.val) 0 := by
    rw [ha, hc]; rfl
  have hl0 : 0 < l.val.length := Nat.pos_of_ne_zero h0
  simp only [alloc.vec.Vec.index_slice_index]
  refine WP.spec_bind (alloc.vec.Vec.index_usize_spec l 0#usize hl0) fun x hx ↦ ?_
  have hx : l.val[0]? = some x := by rw [List.getElem?_eq_getElem hl0, hx]; rfl
  refine WP.spec_bind (array_ne.spec a x) fun r hr ↦ ?_
  rw [ha] at hr
  by_cases heq : node (bytes p.val) (bytes seed.val) (min 10 b.val) 0 = bytes x.val
  · have hr : r = false := by rw [hr, heq]; simp
    subst hr
    rw [ite_eq_right (by simp), WP.spec_ok]
    refine done fun y p' prf' hy hv' ↦ ?_
    rw [hx] at hy
    cases hy
    obtain ⟨rfl, -⟩ : p = p' ∧ prf = prf' := by simpa [hv] using hv'
    exact heq.symm
  · have hr : r = true := by rw [hr]; simpa using heq
    subst hr
    rw [ite_eq_left (by simp), WP.spec_ok]
    refine ⟨⟨fun _ h ↦ heq (h.2.2 x p prf hx hv).symm, fun _ ↦ rfl⟩, ?_⟩
    rintro g ⟨⟩

/-- A new key generation has no nodes yet. -/
theorem Keygen.start.spec (seed : Array Std.U8 32#usize) (b : Std.U32) (hb : b.val ≤ 32) :
    ∃ g, signer.Keygen.new seed b (alloc.vec.Vec.new _) = ok (some g) ∧ KeygenHolds g seed b := by
  obtain ⟨o, ho, h1, h2⟩ := exists_ok (Keygen.new.spec seed b (alloc.vec.Vec.new _))
  cases o with
  | none => exact absurd ⟨hb, by simp, fun _ _ _ h ↦ by simp at h⟩ (h1.1 rfl)
  | some g =>
    obtain ⟨h3, h4, h5, h6⟩ := h2 g rfl
    exact ⟨g, ho, h3, h4, hb, h6, by simp [h5], by simp [h5, level, nodes]⟩

/-- Going on from the nodes of an earlier key generation of the same key. -/
theorem Keygen.resume.spec (seed : Array Std.U8 32#usize) (b : Std.U32) (g : signer.Keygen)
    (hg : KeygenHolds g seed b) : signer.Keygen.new seed b g.nodes = ok (some g) := by
  obtain ⟨o, ho, h1, h2⟩ := exists_ok (Keygen.new.spec seed b g.nodes)
  cases o with
  | none =>
    refine absurd ⟨hg.b_le, hg.count, fun x p prf hx hv ↦ ?_⟩ (h1.1 rfl)
    obtain ⟨rfl, -⟩ : g.p = p ∧ g.prf = prf := by simpa [hg.values] using hv
    have hl : 0 < g.nodes.val.length := (List.getElem?_eq_some_iff.1 hx).1
    have := congrArg (·[0]?) hg.nodes
    rw [level, List.getElem?_map, hx] at this
    simpa [nodes, hl] using this
  | some g' =>
    obtain ⟨h3, h4, h5, h6⟩ := h2 g' rfl
    obtain ⟨h7, h8⟩ : g.p = g'.p ∧ g.prf = g'.prf := by simpa [hg.values] using h6
    have h3 := h3.trans hg.seed_eq.symm
    have h4 := h4.trans hg.b_eq.symm
    rw [ho]
    cases g
    cases g'
    simp_all

end libxmss.Proofs
