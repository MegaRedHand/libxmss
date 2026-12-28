import Libxmss.Proofs.Vrf.Tree

/-! # leanVRF: key generation in steps -/

open Aeneas Aeneas.Std Result
open leanXMSS libxmss.Proofs.Hash
open leanXMSS.Spec (Bytes)
open LeanVrf hiding Bytes

namespace libxmss.Proofs.Vrf

/-- The number of nodes of height `z` above slots of the range. -/
def count (t : vrf.Tree) (z : ℕ) : ℕ := t.last.val / 2 ^ z - t.first.val / 2 ^ z + 1

theorem kept_loop.spec (slots : Std.U64) (hs : slots.val ≤ 2 ^ 32) (n : ℕ) :
    ∀ z : Std.U32, z.val + n = 32 →
      vrf.Tree.kept_loop slots z ⦃ r => r.val ≤ 32 ∧ slots.val ≤ 2 ^ r.val ⦄ := by
  have h1 : (1#u64 : Std.U64).val = 1 := rfl
  induction n with
  | zero =>
    intro z hz
    rw [vrf.Tree.kept_loop]
    have hz : z.val = 32 := by omega
    refine WP.spec_bind (shl64.spec 1#u64 z (by omega) (by rw [hz]; decide)) fun a ha ↦ ?_
    rw [h1, hz] at ha
    rw [ite_eq_right (by scalar_tac), WP.spec_ok, hz]
    exact ⟨le_rfl, hs⟩
  | succ n ih =>
    intro z hz
    rw [vrf.Tree.kept_loop]
    have hp : 2 ^ z.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    refine WP.spec_bind (shl64.spec 1#u64 z (by omega) (by rw [h1, Nat.one_mul]; exact hp)) fun a ha ↦ ?_
    rw [h1, Nat.one_mul] at ha
    by_cases h : a < slots
    · rw [ite_eq_left h]
      refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun z' hz' ↦ ?_
      have hz' : z'.val = z.val + 1 := by simpa using hz'
      exact ih z' (by omega)
    · rw [ite_eq_right h, WP.spec_ok, ← ha]
      exact ⟨by omega, by scalar_tac⟩

/-- The height that a key keeps is at most 16, and has at most `2^16 + 1` nodes. -/
theorem kept.spec (t : vrf.Tree) (ht : t.first.val ≤ t.last.val) :
    t.kept ⦃ r => r.val ≤ 16 ∧ count t r.val ≤ 2 ^ 16 + 1 ⦄ := by
  rw [vrf.Tree.kept]
  refine WP.spec_bind (U32.sub_spec (by scalar_tac)) fun a ha ↦ ?_
  simp only [lift, bind_ok]
  have hc := cast64 a
  have h1 : (1#u64 : Std.U64).val = 1 := rfl
  refine WP.spec_bind (U64.add_spec (by scalar_tac)) fun slots hs ↦ ?_
  have hs : slots.val = t.last.val - t.first.val + 1 := by omega
  refine WP.spec_bind (kept_loop.spec slots (by scalar_tac) 32 0#u32 rfl) fun z ⟨hz, hz'⟩ ↦ ?_
  refine WP.spec_bind (U32.div_spec z (by decide)) fun h hh ↦ ?_
  have h2 : (2#u32 : Std.U32).val = 2 := rfl
  rw [h2] at hh
  refine WP.spec_mono (U32.sub_spec (by scalar_tac)) fun r hr ↦ ?_
  have hr : r.val = z.val - z.val / 2 := by omega
  refine ⟨by omega, ?_⟩
  have e : 2 ^ z.val = 2 ^ (z.val - r.val) * 2 ^ r.val := by
    rw [← pow_add]; congr 1; omega
  have hle : t.last.val / 2 ^ r.val ≤ t.first.val / 2 ^ r.val + 2 ^ (z.val - r.val) := by
    rw [← Nat.add_mul_div_right _ _ (Nat.two_pow_pos r.val), ← e]
    exact Nat.div_le_div_right (by omega)
  have : 2 ^ (z.val - r.val) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold count
  omega

/-- `count`, as `left` and `new` compute it. -/
theorem count.spec (t : vrf.Tree) (ht : t.first.val ≤ t.last.val) (h : Std.U32) (hh : h.val ≤ 16)
    (hc : count t h.val ≤ 2 ^ 16 + 1) :
    (do let i ← t.last >>> h
        let j ← t.first >>> h
        let d ← i - j
        let d' ← lift (UScalar.cast .Usize d)
        d' + 1#usize) ⦃ r => r.val = count t h.val ⦄ := by
  refine WP.spec_bind (shr32.spec _ h (by omega)) fun i hi ↦ ?_
  refine WP.spec_bind (shr32.spec _ h (by omega)) fun j hj ↦ ?_
  have := Nat.div_le_div_right (c := 2 ^ h.val) ht
  refine WP.spec_bind (U32.sub_spec (by omega)) fun d hd ↦ ?_
  simp only [lift, bind_ok]
  unfold count at hc ⊢
  have hcast := to_usize d (by scalar_tac)
  refine WP.spec_mono (Usize.add_spec (by have := usize_max; scalar_tac)) fun r hr ↦ ?_
  have : (1#usize : Std.Usize).val = 1 := rfl
  omega

/-- What the theorems assume of `parallel::vrf_nodes`: it gives the nodes that one thread gives. Only for
the arguments of `Keygen::advance`: more than one thread, the engine of this computer, and nodes of a
height that a key keeps, above slots of the range. -/
def ParallelNodes : Prop :=
  ∀ (n : Std.Usize) (t : vrf.Tree) (z : Std.U32) (a b : Std.U64), 1 < n.val →
    t.first.val ≤ t.last.val → t.kept = ok z → t.first.val / 2 ^ z.val ≤ a.val → a.val ≤ b.val →
    b.val ≤ t.last.val / 2 ^ z.val + 1 →
    parallel.vrf_nodes dispatch.detected n t z a b ⦃ r =>
      r.val.length = b.val - a.val ∧ Made t z.val a.val r ⦄

/-- A key generation that can go on, from any nodes: also from wrong ones. -/
structure KeygenOk (g : vrf.Keygen) (seed : Array Std.U8 32#usize) (first last : Std.U32) : Prop where
  tree : g.tree = ⟨seed, first, last⟩
  range : first.val ≤ last.val
  height : g.tree.kept = ok g.height
  length : g.nodes.val.length ≤ count g.tree g.height.val

/-- The nodes made so far are the first ones of the height that the key keeps. -/
structure KeygenHolds (g : vrf.Keygen) (seed : Array Std.U8 32#usize) (first last : Std.U32) : Prop
    extends KeygenOk g seed first last where
  nodes : Made g.tree g.height.val (first.val / 2 ^ g.height.val) g.nodes

theorem KeygenOk.kept {g : vrf.Keygen} {seed : Array Std.U8 32#usize} {first last : Std.U32}
    (h : KeygenOk g seed first last) :
    g.height.val ≤ 16 ∧ count g.tree g.height.val ≤ 2 ^ 16 + 1 := by
  have := kept.spec g.tree (by rw [h.tree]; exact h.range)
  rwa [h.height, WP.spec_ok] at this

theorem same.spec (a b : Value) : vrf.same a b ⦃ r => r = true ↔ bytes a.val = bytes b.val ⦄ := by
  have hV : vrf_lanes.VALUE_LEN.val = 40 := by rw [vrf_lanes.VALUE_LEN]; rfl
  have la : a.val.length = 40 := by simp
  have lb : b.val.length = 40 := by simp
  suffices H : ∀ (n : ℕ) (i : Std.Usize), i.val + n = 40 → (∀ j < i.val, a.val[j]! = b.val[j]!) →
      vrf.same_loop a b i ⦃ r => r = true ↔ bytes a.val = bytes b.val ⦄ from
    H 40 0#usize rfl (fun j hj ↦ by simp at hj)
  intro n
  induction n with
  | zero =>
    intro i hi h
    rw [vrf.same_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    refine ⟨fun _ ↦ congrArg bytes (List.ext_getElem (by rw [la, lb]) fun j h1 h2 ↦ ?_), fun _ ↦ rfl⟩
    have := h j (by omega)
    rwa [getElem!_pos a.val j h1, getElem!_pos b.val j h2] at this
  | succ n ih =>
    intro i hi h
    rw [vrf.same_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (index.spec a i (by simp; omega)) fun x hx ↦ ?_
    refine WP.spec_bind (index.spec b i (by simp; omega)) fun y hy ↦ ?_
    by_cases hxy : x = y
    · rw [ite_eq_right (by simp [hxy])]
      refine WP.spec_bind (Usize.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
      have hi' : i'.val = i.val + 1 := by simpa using hi'
      refine ih i' (by omega) fun j hj ↦ ?_
      by_cases hji : j = i.val
      · rw [hji, ← hx, ← hy, hxy]
      · exact h j (by omega)
    · rw [ite_eq_left (by simp [hxy]), WP.spec_ok]
      refine ⟨fun h ↦ by simp at h, fun h ↦ absurd ?_ hxy⟩
      rw [hx, hy, bytes_injective h]

/-- The first node, if there is one, is that of the key. `Keygen::new` checks no other. -/
def FirstRight (t : vrf.Tree) (l : Values) : Prop :=
  ∀ (x : Value) (z : Std.U32), l.val[0]? = some x → t.kept = ok z →
    bytes x.val = nodeOf t z.val (t.first.val / 2 ^ z.val)

/-- `Keygen::new` takes any nodes, and gives `none` exactly if there is no slot, or there are more nodes
than the key has, or the first is not of the key. -/
theorem Keygen.new.spec (seed : Array Std.U8 32#usize) (first last : Std.U32) (l : Values) :
    vrf.Keygen.new seed first last l ⦃ o =>
      let t : vrf.Tree := ⟨seed, first, last⟩
      (o = none ↔ ¬ (first.val ≤ last.val ∧ (∀ z, t.kept = ok z → l.val.length ≤ count t z.val) ∧
        FirstRight t l)) ∧
      ∀ g, o = some g → g.tree = t ∧ t.kept = ok g.height ∧ g.nodes = l ⦄ := by
  rw [vrf.Keygen.new, vrf.Keygen.start]
  by_cases hr : first > last
  · rw [ite_eq_left hr, WP.spec_ok]
    have : ¬ first.val ≤ last.val := by scalar_tac
    exact ⟨by simp [this], by simp⟩
  have hr' : first.val ≤ last.val := by scalar_tac
  rw [ite_eq_right hr]
  obtain ⟨z, hz, h16, hcnt⟩ := exists_ok (kept.spec ⟨seed, first, last⟩ hr')
  simp only [hz, bind_ok, ok.injEq, FirstRight]
  have := count.spec ⟨seed, first, last⟩ hr' z h16 hcnt
  generalize ht : (⟨seed, first, last⟩ : vrf.Tree) = t at *
  have hf : t.first = first := by rw [← ht]
  have hl : t.last = last := by rw [← ht]
  rw [← hf, ← hl] at hr' ⊢
  refine WP.spec_bind (shr32.spec _ z (by omega)) fun i hi ↦ ?_
  refine WP.spec_bind (shr32.spec _ z (by omega)) fun j hj ↦ ?_
  have hle := Nat.div_le_div_right (c := 2 ^ z.val) hr'
  refine WP.spec_bind (U32.sub_spec (by omega)) fun d hd ↦ ?_
  simp only [lift, bind_ok]
  have hcast := to_usize d (by scalar_tac)
  have h1 : (1#usize : Std.Usize).val = 1 := rfl
  have hcd : count t z.val = d.val + 1 := by unfold count; omega
  refine WP.spec_bind (Usize.add_spec (by have := usize_max; omega)) fun c hc ↦ ?_
  have hc : c.val = count t z.val := by omega
  by_cases hle : alloc.vec.Vec.len l > c
  · rw [ite_eq_left hle, WP.spec_ok]
    have : ¬ l.val.length ≤ count t z.val := by rw [← hc]; scalar_tac
    refine ⟨⟨fun _ h ↦ this (h.2.1 z rfl), fun _ ↦ rfl⟩, by simp⟩
  have hlen : l.val.length ≤ count t z.val := by rw [← hc]; scalar_tac
  rw [ite_eq_right hle]
  have done (h : ∀ x, l.val[0]? = some x → bytes x.val = nodeOf t z.val (t.first.val / 2 ^ z.val)) :
      ((some ⟨t, z, l⟩ : Option vrf.Keygen) = none ↔ ¬ (t.first.val ≤ t.last.val ∧
        (∀ y, z = y → l.val.length ≤ count t y.val) ∧ ∀ x y, l.val[0]? = some x → z = y →
          bytes x.val = nodeOf t y.val (t.first.val / 2 ^ y.val))) ∧
      ∀ g, some (⟨t, z, l⟩ : vrf.Keygen) = some g → g.tree = t ∧ z = g.height ∧ g.nodes = l := by
    have h' : ∀ (x : Value) (y : Std.U32), l.val[0]? = some x → z = y →
        bytes x.val = nodeOf t y.val (t.first.val / 2 ^ y.val) := by
      rintro x _ hx rfl; exact h x hx
    refine ⟨⟨fun h ↦ (by cases h), fun h2 ↦ absurd ⟨hr', fun y hy ↦ hy ▸ hlen, h'⟩ h2⟩, ?_⟩
    rintro g ⟨⟩
    exact ⟨rfl, rfl, rfl⟩
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  by_cases h0 : l.val.length = 0
  · rw [ite_eq_left (by simpa using h0), WP.spec_ok]
    refine done fun x hx ↦ ?_
    rw [List.length_eq_zero_iff.1 h0] at hx
    cases hx
  rw [ite_eq_right (by simpa using h0)]
  simp only [dispatch.Engine.detect, bind_ok]
  have hj64 := cast64 j
  have h1' : (1#u64 : Std.U64).val = 1 := rfl
  refine WP.spec_bind (U64.add_spec (by scalar_tac)) fun j' hj' ↦ ?_
  have hj' : j'.val = t.first.val / 2 ^ z.val + 1 := by omega
  have hbound : (t.first.val / 2 ^ z.val + 1) * 2 ^ z.val ≤ 2 ^ 32 := by
    have e : 2 ^ 32 = 2 ^ (32 - z.val) * 2 ^ z.val := by rw [← pow_add]; congr 1; omega
    rw [e]
    refine Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 ?_))
    rw [← e]; scalar_tac
  refine WP.spec_bind (tree_nodes.spec t hr' _ z _ j' (by omega) (by omega) (by rw [hj']; exact hbound)
    (by omega)) fun v ⟨hv, hm⟩ ↦ ?_
  have hv1 : v.val.length = 1 := by omega
  refine WP.spec_bind (vec_index.spec v 0#usize (by rw [hv1]; decide)) fun a ha ↦ ?_
  have hl0 : 0 < l.val.length := Nat.pos_of_ne_zero h0
  refine WP.spec_bind (vec_index.spec l 0#usize hl0) fun b hb ↦ ?_
  have ha : bytes a.val = nodeOf t z.val (t.first.val / 2 ^ z.val) := by
    rw [ha]
    have := hm 0 (by omega)
    rwa [Nat.add_zero, hj64, hj] at this
  have hb : l.val[0]? = some b := by
    rw [List.getElem?_eq_getElem hl0, hb]; exact congrArg some (getElem!_pos ..).symm
  refine WP.spec_bind (same.spec a b) fun r hr2 ↦ ?_
  rw [ha] at hr2
  by_cases heq : r = true
  · rw [ite_eq_left heq, WP.spec_ok]
    refine done fun x hx ↦ ?_
    rw [hb] at hx
    cases hx
    exact (hr2.1 heq).symm
  · rw [ite_eq_right heq, WP.spec_ok]
    exact ⟨⟨fun _ h ↦ heq (hr2.2 (h.2.2 b z hb rfl).symm), fun _ ↦ rfl⟩, by simp⟩

/-- A new key generation has no nodes yet. -/
theorem Keygen.start.spec (seed : Array Std.U8 32#usize) (first last : Std.U32)
    (h : first.val ≤ last.val) : ∃ g, vrf.Keygen.new seed first last (alloc.vec.Vec.new _) =
      ok (some g) ∧ KeygenHolds g seed first last ∧ g.nodes.val.length = 0 := by
  obtain ⟨o, ho, h1, h2⟩ := exists_ok (Keygen.new.spec seed first last (alloc.vec.Vec.new _))
  cases o with
  | none => exact absurd ⟨h, fun _ _ ↦ by simp, fun _ _ h ↦ by simp at h⟩ (h1.1 rfl)
  | some g =>
    obtain ⟨h3, h4, h5⟩ := h2 g rfl
    exact ⟨g, ho, ⟨⟨h3, h, h3 ▸ h4, by simp [h5]⟩, fun j hj ↦ by simp [h5] at hj⟩, by simp [h5]⟩

/-- Going on from the nodes of an earlier key generation of the same key. -/
theorem Keygen.resume.spec (seed : Array Std.U8 32#usize) (first last : Std.U32) (g : vrf.Keygen)
    (hg : KeygenHolds g seed first last) :
    vrf.Keygen.new seed first last g.nodes = ok (some g) := by
  obtain ⟨o, ho, h1, h2⟩ := exists_ok (Keygen.new.spec seed first last g.nodes)
  have ht := hg.tree
  have hk := hg.height
  rw [ht] at hk
  cases o with
  | none =>
    refine absurd ⟨hg.range, fun z hz ↦ ?_, fun x z hx hz ↦ ?_⟩ (h1.1 rfl)
    · obtain rfl : g.height = z := by simpa using hk.symm.trans hz
      rw [← ht]; exact hg.length
    · obtain rfl : g.height = z := by simpa using hk.symm.trans hz
      have hl : 0 < g.nodes.val.length := (List.getElem?_eq_some_iff.1 hx).1
      have := hg.nodes 0 hl
      rw [getElem!_pos g.nodes.val 0 hl, (List.getElem?_eq_some_iff.1 hx).2, ht] at this
      exact this
  | some g' =>
    obtain ⟨h3, h4, h5⟩ := h2 g' rfl
    have h6 : g'.height = g.height := by simpa using h4.symm.trans hk
    rw [ho]
    cases g
    cases g'
    simp_all

/-- Whatever nodes `Keygen::new` accepts, it can go on. Only the first one is right for sure. -/
theorem Keygen.new.ok (seed : Array Std.U8 32#usize) (first last : Std.U32) (l : Values)
    (g : vrf.Keygen) (h : vrf.Keygen.new seed first last l = ok (some g)) :
    KeygenOk g seed first last ∧ g.nodes = l := by
  have hs := Keygen.new.spec seed first last l
  rw [h, WP.spec_ok] at hs
  obtain ⟨h1, h2⟩ := hs
  obtain ⟨h3, h4, h5⟩ := h2 g rfl
  obtain ⟨h6, h7, -⟩ := not_not.1 (mt h1.2 (by simp))
  refine ⟨⟨h3, h6, h3 ▸ h4, ?_⟩, h5⟩
  rw [h3, h5]; exact h7 _ h4

/-- `Keygen::nodes`: the nodes made so far. -/
theorem Keygen.nodes.spec (g : vrf.Keygen) :
    vrf.Keygen.impl.nodes g ⦃ r => r.val = g.nodes.val ⦄ := by
  rw [vrf.Keygen.impl.nodes, WP.spec_ok, deref_val]

/-- `Keygen::left`: the nodes not made yet. -/
theorem Keygen.left.spec {seed : Array Std.U8 32#usize} {first last : Std.U32} {g : vrf.Keygen}
    (hg : KeygenOk g seed first last) :
    g.left ⦃ n => n.val = count g.tree g.height.val - g.nodes.val.length ⦄ := by
  obtain ⟨h16, hc⟩ := hg.kept
  have hr : g.tree.first.val ≤ g.tree.last.val := by rw [hg.tree]; exact hg.range
  have hlen := hg.length
  rw [vrf.Keygen.left]
  refine WP.spec_bind (shr32.spec _ _ (by omega)) fun j hj ↦ ?_
  refine WP.spec_bind (shr32.spec _ _ (by omega)) fun i hi ↦ ?_
  have hle := Nat.div_le_div_right (c := 2 ^ g.height.val) hr
  refine WP.spec_bind (U32.sub_spec (by omega)) fun d hd ↦ ?_
  simp only [lift, bind_ok]
  have hcast := to_usize d (by scalar_tac)
  have h1 : (1#usize : Std.Usize).val = 1 := rfl
  have hcd : count g.tree g.height.val = d.val + 1 := by unfold count; omega
  refine WP.spec_bind (Usize.add_spec (by have := usize_max; omega)) fun c hc' ↦ ?_
  refine WP.spec_mono (Usize.sub_spec (by scalar_tac)) fun r hr ↦ ?_
  have := alloc.vec.Vec.len_val g.nodes
  scalar_tac

/-- `r` is `v` and then nodes from index `i` on. -/
def Appended (t : vrf.Tree) (z i : ℕ) (v r : Values) : Prop :=
  ∃ x, r.val = v.val ++ x ∧ ∀ j < x.length, bytes x[j]!.val = nodeOf t z (i + j)

theorem Appended.made {t : vrf.Tree} {z start : ℕ} {v r : Values} (h : Made t z start v)
    (hr : Appended t z (start + v.val.length) v r) : Made t z start r := by
  obtain ⟨x, hx, h'⟩ := hr
  intro j hj
  rw [hx] at hj ⊢
  rw [List.length_append] at hj
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
  by_cases hjv : j < v.val.length
  · rw [ite_eq_left hjv, ← List.getElem!_eq_getElem?_getD]; exact h j hjv
  · rw [ite_eq_right hjv, ← List.getElem!_eq_getElem?_getD, h' _ (by omega)]
    congr 1; omega

theorem Appended.trans {t : vrf.Tree} {z i : ℕ} {v w v' r : Values} (hw : Made t z i w)
    (hv : v'.val = v.val ++ w.val) (h : Appended t z (i + w.val.length) v' r) : Appended t z i v r := by
  obtain ⟨x, hx, h'⟩ := h
  refine ⟨w.val ++ x, by rw [hx, hv, List.append_assoc], fun j hj ↦ ?_⟩
  rw [List.length_append] at hj
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
  by_cases hjw : j < w.val.length
  · rw [ite_eq_left hjw, ← List.getElem!_eq_getElem?_getD]; exact hw j hjw
  · rw [ite_eq_right hjw, ← List.getElem!_eq_getElem?_getD, h' _ (by omega)]
    congr 1; omega

/-- One thread appends the nodes from `i` to `stop`. -/
theorem advance_loop.spec (t : vrf.Tree) (ht : t.first.val ≤ t.last.val) (e : dispatch.Engine)
    (z : Std.U32) (hz : z.val ≤ 16) (stop step : Std.U64) (hstep : 0 < step.val) (start : ℕ)
    (hstop : stop.val * 2 ^ z.val ≤ 2 ^ 32) (hlen : stop.val - start < 2 ^ 17) (n : ℕ) :
    ∀ (v : Values) (i : Std.U64), stop.val - i.val ≤ n → i.val ≤ stop.val →
      start + v.val.length = i.val →
      vrf.Keygen.advance_loop t.seed t.first t.last z v stop e step i ⦃ r =>
        start + r.val.length = stop.val ∧ Appended t z.val i.val v r ⦄ := by
  have nil (i : ℕ) (v : Values) : Appended t z.val i v v := ⟨[], by simp, by simp⟩
  have h32 : stop.val ≤ 2 ^ 32 := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hstop
  induction n with
  | zero =>
    intro v i hn hi hv
    rw [vrf.Keygen.advance_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨by omega, nil _ _⟩
  | succ n ih =>
    intro v i hn hi hv
    rw [vrf.Keygen.advance_loop]
    by_cases hlt : i < stop
    swap
    · rw [ite_eq_right hlt, WP.spec_ok]
      exact ⟨by scalar_tac, nil _ _⟩
    rw [ite_eq_left hlt]
    have hlt : i.val < stop.val := by scalar_tac
    refine WP.spec_bind (U64.sub_spec (by omega)) fun d hd ↦ ?_
    refine WP.spec_bind (Pₘ := fun x : Std.U64 ↦ i.val < x.val ∧ x.val ≤ stop.val) ?_
      fun x ⟨hx1, hx2⟩ ↦ ?_
    · by_cases h : d < step
      · rw [ite_eq_left h, WP.spec_ok]; exact ⟨hlt, le_rfl⟩
      · rw [ite_eq_right h]
        refine WP.spec_mono (U64.add_spec (by scalar_tac)) fun x hx ↦ ?_
        constructor <;> scalar_tac
    refine WP.spec_bind (tree_nodes.spec t ht e z i x (by omega) hx1.le
      ((Nat.mul_le_mul_right _ hx2).trans hstop) (by omega)) fun w ⟨hw, hmw⟩ ↦ ?_
    refine WP.spec_bind (vrf_append.spec v _ (by rw [deref_val, hw]; omega)) fun v' hv' ↦ ?_
    rw [deref_val] at hv'
    refine WP.spec_mono (ih v' x (by omega) hx2 (by rw [hv', List.length_append, hw]; omega))
      fun r ⟨h1, h2⟩ ↦ ⟨h1, .trans hmw hv' ?_⟩
    rwa [hw, Nat.add_sub_cancel' hx1.le]

/-- `advance` appends nodes of the key, `c` or all that are left, whatever the nodes before are. -/
theorem Keygen.advance.any (seed : Array Std.U8 32#usize) (first last : Std.U32) (g : vrf.Keygen)
    (hg : KeygenOk g seed first last) (c threads : Std.Usize)
    (hp : threads.val ≤ 1 ∨ ParallelNodes) :
    g.advance c threads ⦃ g' => KeygenOk g' seed first last ∧ g'.height = g.height ∧
      Appended g.tree g.height.val (first.val / 2 ^ g.height.val + g.nodes.val.length) g.nodes g'.nodes ∧
      g'.nodes.val.length = min (g.nodes.val.length + c.val) (count g.tree g.height.val) ⦄ := by
  obtain ⟨h16, hc⟩ := hg.kept
  have hr : g.tree.first.val ≤ g.tree.last.val := by rw [hg.tree]; exact hg.range
  have hlen := hg.length
  have hf : g.tree.first = first := by rw [hg.tree]
  rw [vrf.Keygen.advance]
  refine WP.spec_bind (shr32.spec _ _ (by omega)) fun j hj ↦ ?_
  simp only [lift, bind_ok, dispatch.Engine.detect]
  have hj64 := cast64 j
  have hn64 := usize64 (alloc.vec.Vec.len g.nodes)
  rw [alloc.vec.Vec.len_val] at hn64
  have hn64 : (UScalar.cast .U64 (alloc.vec.Vec.len g.nodes)).val = g.nodes.val.length := hn64
  refine WP.spec_bind (U64.add_spec (by scalar_tac)) fun a ha ↦ ?_
  refine WP.spec_bind (Keygen.left.spec hg) fun left hleft ↦ ?_
  refine WP.spec_bind (Pₘ := fun x : Std.Usize ↦ x.val = min c.val left.val) ?_ fun x hx ↦ ?_
  · by_cases h : c < left
    · rw [ite_eq_left h, WP.spec_ok]; scalar_tac
    · rw [ite_eq_right h, WP.spec_ok]; scalar_tac
  have hx64 := usize64 x
  refine WP.spec_bind (U64.add_spec (by scalar_tac)) fun b hb ↦ ?_
  set s := g.tree.first.val / 2 ^ g.height.val with hs
  have ha : a.val = s + g.nodes.val.length := by omega
  have hb : b.val = s + min (g.nodes.val.length + c.val) (count g.tree g.height.val) := by omega
  have hlast : b.val ≤ g.tree.last.val / 2 ^ g.height.val + 1 := by
    have := Nat.div_le_div_right (c := 2 ^ g.height.val) hr
    unfold count at hb; omega
  have hb32 : b.val * 2 ^ g.height.val ≤ 2 ^ 32 := by
    have e : 2 ^ 32 = 2 ^ (32 - g.height.val) * 2 ^ g.height.val := by rw [← pow_add]; congr 1; omega
    rw [e]
    refine Nat.mul_le_mul_right _ (hlast.trans (Nat.succ_le_of_lt
      ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 ?_)))
    rw [← e]; scalar_tac
  have done (v : Values) (h1 : s + v.val.length = b.val) (h2 : Appended g.tree g.height.val a.val g.nodes v) :
      KeygenOk { g with nodes := v } seed first last ∧ g.height = g.height ∧
        Appended g.tree g.height.val (first.val / 2 ^ g.height.val + g.nodes.val.length) g.nodes v ∧
        v.val.length = min (g.nodes.val.length + c.val) (count g.tree g.height.val) :=
    ⟨⟨hg.tree, hg.range, hg.height, by simp only; omega⟩, rfl, by rwa [← hf, ← hs, ← ha], by omega⟩
  by_cases ht : threads ≤ 1#usize
  · rw [ite_eq_left ht]
    refine WP.spec_bind (Pₘ := fun x : Std.U64 ↦ 0 < x.val) ?_ fun step hstep ↦ ?_
    · rw [vrf.Tree.step]
      refine WP.spec_bind (U32.sub_spec (by scalar_tac)) fun d hd ↦ ?_
      have : (16#u32 : Std.U32).val = 16 := rfl
      have h1 : (1#u64 : Std.U64).val = 1 := rfl
      refine WP.spec_mono (shl64.spec 1#u64 d (by omega) ?_) fun x hx ↦ by rw [hx, h1]; positivity
      rw [h1, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    refine WP.spec_bind (advance_loop.spec g.tree hr _ g.height h16 b step hstep s hb32 (by omega)
      b.val g.nodes a (by omega) (by omega) ha.symm) fun v ⟨h1, h2⟩ ↦ ?_
    exact (WP.spec_ok _).2 (done v h1 h2)
  · rw [ite_eq_right ht]
    have hp : ParallelNodes := hp.resolve_left (by scalar_tac)
    refine WP.spec_bind (hp threads g.tree g.height a b (by scalar_tac) hr hg.height (by omega)
      (by omega) hlast) fun w ⟨hw, hmw⟩ ↦ ?_
    refine WP.spec_bind (vrf_append.spec g.nodes _ (by rw [deref_val, hw]; omega)) fun v hv ↦ ?_
    rw [deref_val] at hv
    exact (WP.spec_ok _).2 (done v (by rw [hv, List.length_append, hw]; omega) ⟨w.val, hv, hmw⟩)

/-- Making more nodes keeps them right: `c` more, or all that are left. -/
theorem Keygen.advance.spec (seed : Array Std.U8 32#usize) (first last : Std.U32) (g : vrf.Keygen)
    (hg : KeygenHolds g seed first last) (c threads : Std.Usize)
    (hp : threads.val ≤ 1 ∨ ParallelNodes) :
    g.advance c threads ⦃ g' => KeygenHolds g' seed first last ∧ g'.height = g.height ∧
      g'.nodes.val.length = min (g.nodes.val.length + c.val) (count g.tree g.height.val) ⦄ := by
  refine WP.spec_mono (Keygen.advance.any seed first last g hg.toKeygenOk c threads hp)
    fun g' ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, ?_⟩, h2, h4⟩
  rw [h1.tree, h2, ← hg.tree]
  exact h3.made hg.nodes

end libxmss.Proofs.Vrf
