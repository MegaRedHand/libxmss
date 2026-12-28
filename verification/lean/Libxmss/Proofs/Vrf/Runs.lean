import Libxmss.Proofs.Vrf.Engine
import Libxmss.Proofs.Vrf.Nodes

/-! # leanVRF: consecutive nodes of one height, and the heights above them -/

open Aeneas Aeneas.Std Result
open leanXMSS libxmss.Proofs.Hash
open leanXMSS.Spec (Bytes)
open LeanVrf hiding Bytes

namespace libxmss.Proofs.Vrf

/-- A value: 40 bytes. -/
abbrev Value := Array Std.U8 40#usize

/-- Values in a Rust vector. -/
abbrev Values := alloc.vec.Vec Value

instance : Inhabited vrf.Run := ⟨⟨0#u64, alloc.vec.Vec.new _⟩⟩

/-- From height `low` on, `F z i`, node `i` of height `z`, is made as in the tree `t`. Below `low`, and at
`low` above slots of the range, the nodes may be any: those of a stored key are not checked. -/
structure Grows (t : vrf.Tree) (F : ℕ → ℕ → Bytes) (low : ℕ) : Prop where
  outside : ∀ z, low ≤ z → ∀ i, ¬ Covers t z i → F z i = surrogate (bytes t.seed.val) i z
  above : ∀ z, low ≤ z → ∀ i, Covers t (z + 1) i →
    F (z + 1) i = node (F z (2 * i)) (F z (2 * i + 1))

theorem grows_node {t : vrf.Tree} (ht : t.first.val ≤ t.last.val) (low : ℕ) :
    Grows t (nodeOf t) low :=
  ⟨fun _ _ _ h ↦ node_outside ht h, fun _ _ _ h ↦ node_succ ht h⟩

/-- `r` is the nodes `start` to `start + len - 1` of height `z`. -/
structure RunIs (F : ℕ → ℕ → Bytes) (z start len : ℕ) (r : vrf.Run) : Prop where
  start_eq : r.start.val = start
  length : r.nodes.val.length = len
  value : ∀ i < len, bytes r.nodes.val[i]!.val = F z (start + i)

/-- `l` is the heights `low` to `top` below the nodes `start` to `start + len - 1` of height `top`. -/
structure LevelsAre (F : ℕ → ℕ → Bytes) (low top start len : ℕ) (l : alloc.vec.Vec vrf.Run) : Prop where
  length : l.val.length = top + 1 - low
  run : ∀ z, low ≤ z → z ≤ top →
    RunIs F z (start * 2 ^ (top - z)) (len * 2 ^ (top - z)) l.val[z - low]!

/-- Reading a vector. -/
theorem vec_index.spec {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Std.Usize)
    (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  refine WP.spec_mono (alloc.vec.Vec.index_usize_spec v i h) fun x hx ↦ ?_
  rw [hx, getElem!_pos v.val i.val h]

theorem getElem!_push {α : Type} [Inhabited α] (l : List α) (x : α) (i : ℕ) :
    (l ++ [x])[i]! = if i = l.length then x else l[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
  by_cases h : i < l.length
  · simp [h, h.ne]
  · by_cases h' : i = l.length
    · simp [h']
    · have : i - l.length ≠ 0 := by omega
      simp [h, h', List.getElem?_eq_none (by simp; omega : [x].length ≤ i - l.length)]

theorem Run.node.spec {F : ℕ → ℕ → Bytes} {z start len : ℕ} {r : vrf.Run} (h : RunIs F z start len r)
    (i : Std.U64) (h0 : start ≤ i.val) (h1 : i.val < start + len) (hl : len < 2 ^ 32) :
    r.node i ⦃ x => bytes x.val = F z i.val ⦄ := by
  rw [vrf.Run.node]
  have hs := h.start_eq
  refine WP.spec_bind (U64.sub_spec (by scalar_tac)) fun a ha ↦ ?_
  have ha : a.val = i.val - start := by omega
  simp only [lift, bind_ok]
  have hc := to_usize a (by omega)
  refine WP.spec_mono (vec_index.spec r.nodes _ (by rw [hc, h.length]; omega)) fun x hx ↦ ?_
  rw [hx, hc, h.value _ (by omega), ha, Nat.add_sub_cancel' h0]

theorem prune_loop.spec (t : vrf.Tree) (F : ℕ → ℕ → Bytes) (z : Std.U32) (hz : z.val < 64)
    (hF : ∀ i, ¬ Covers t z.val i → F z.val i = surrogate (bytes t.seed.val) i z.val) (start len : ℕ) (hl : start + len < 2 ^ 64) (n : ℕ) :
    ∀ (r : vrf.Run) (i : Std.Usize), i.val + n = len → r.start.val = start →
      r.nodes.val.length = len →
      (∀ j < len, j < i.val ∨ Covers t z.val (start + j) →
        bytes r.nodes.val[j]!.val = F z.val (start + j)) →
      vrf.Tree.prune_loop t z r i ⦃ x => RunIs F z.val start len ⟨x.1, x.2⟩ ⦄ := by
  induction n with
  | zero =>
    intro r i hi hs hr hv
    rw [vrf.Tree.prune_loop]
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨hs, hr, fun j hj ↦ hv j hj (.inl (by omega))⟩
  | succ n ih =>
    intro r i hi hs hr hv
    rw [vrf.Tree.prune_loop]
    rw [ite_eq_left (by scalar_tac)]
    simp only [lift, bind_ok]
    refine WP.spec_bind (U64.add_spec (by rw [usize64]; scalar_tac)) fun a ha ↦ ?_
    have ha : a.val = start + i.val := by rw [ha, usize64, hs]
    refine WP.spec_bind (outside.spec t z a hz) fun b hb ↦ ?_
    refine WP.spec_bind (Pₘ := fun v : Values ↦ v.val.length = len ∧
      ∀ j < len, j < i.val + 1 ∨ Covers t z.val (start + j) →
        bytes v.val[j]!.val = F z.val (start + j)) ?_ fun v hv' ↦ ?_
    · by_cases hc : Covers t z.val a.val
      · have : b = false := by simpa [hc] using hb
        subst this
        rw [ite_eq_right (by simp), WP.spec_ok]
        refine ⟨hr, fun j hj h ↦ hv j hj ?_⟩
        by_cases hji : j = i.val
        · right; rwa [hji, ← ha]
        · exact h.imp_left fun h ↦ by omega
      · have : b = true := by simpa [hc] using hb
        subst this
        rw [ite_eq_left rfl]
        refine WP.spec_bind (surrogate.spec t z a (by omega)) fun s hsur ↦ ?_
        rw [alloc.vec.Vec.index_mut_slice_index]
        refine WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec r.nodes i
          (show i.val < r.nodes.val.length by omega)) ?_
        rintro ⟨x, back⟩ ⟨-, hback⟩
        change ok (back s) ⦃ _ ⦄
        rw [WP.spec_ok, hback]
        refine ⟨by simpa using hr, fun j hj h ↦ ?_⟩
        rw [alloc.vec.Vec.set_val_eq, getElem!_set _ _ _ _ (by omega)]
        by_cases hji : j = i.val
        · rw [ite_eq_left hji, hsur, ← hF _ hc, ha, hji]
        · rw [ite_eq_right hji]
          exact hv j hj (h.imp_left fun h ↦ by omega)
    · refine WP.spec_bind (Usize.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
      have hi' : i'.val = i.val + 1 := by simpa using hi'
      exact ih _ i' (by omega) hs hv'.1 fun j hj h ↦ hv'.2 j hj (by rwa [← hi'])

/-- `prune` puts the surrogates in their places. -/
theorem prune.spec (t : vrf.Tree) (F : ℕ → ℕ → Bytes) (z : Std.U32) (hz : z.val < 64)
    (hF : ∀ i, ¬ Covers t z.val i → F z.val i = surrogate (bytes t.seed.val) i z.val)
    (r : vrf.Run) (start len : ℕ) (hl : start + len < 2 ^ 64)
    (hs : r.start.val = start) (hr : r.nodes.val.length = len)
    (hv : ∀ j < len, Covers t z.val (start + j) →
      bytes r.nodes.val[j]!.val = F z.val (start + j)) :
    t.prune z r ⦃ x => RunIs F z.val start len x ⦄ := by
  rw [vrf.Tree.prune]
  refine WP.spec_bind (prune_loop.spec t F z hz hF start len hl len r 0#usize (by simp) hs hr
    fun j hj h ↦ hv j hj (h.resolve_left (by simp))) ?_
  rintro ⟨a, b⟩ h
  exact (WP.spec_ok _).2 h

/-- `above` gives the nodes above whole pairs. -/
theorem above.spec (t : vrf.Tree) {F : ℕ → ℕ → Bytes} {low : ℕ} (hF : Grows t F low)
    (e : dispatch.Engine) (z : Std.U32) (hlow : low ≤ z.val) (hz : z.val < 63) (start len : ℕ) (hl : 2 * (start + len) < 2 ^ 64)
    (hl' : 2 * len < 2 ^ 32) (r : vrf.Run) (h : RunIs F z.val (2 * start) (2 * len) r) :
    t.above e z r ⦃ x => RunIs F (z.val + 1) start len x ⦄ := by
  rw [vrf.Tree.above]
  have hs := h.start_eq
  have hr := h.length
  refine WP.spec_bind (U64.div_spec r.start (by decide)) fun a ha ↦ ?_
  have ha : a.val = start := by
    have : (2#u64 : Std.U64).val = 2 := rfl
    rw [ha, this]; omega
  have hd : (alloc.vec.Vec.deref r.nodes).val = r.nodes.val := by
    simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hn : (alloc.vec.Vec.deref r.nodes).length = 2 * len := by
    rw [← hr, ← hd]
  refine WP.spec_bind (pairs.spec e _ (by omega)) fun v hv ↦ ?_
  rw [hn, Nat.mul_div_cancel_left _ (by decide), hd] at hv
  refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun z' hz' ↦ ?_
  have hz' : z'.val = z.val + 1 := by simpa using hz'
  rw [← hz']
  refine prune.spec t F z' (by omega) (hF.outside _ (by omega)) _ start len (by omega) ha hv.1 fun j hj hc ↦ ?_
  rw [hv.2 j hj, h.value _ (by omega), h.value _ (by omega), hz', hF.above _ hlow _ (hz' ▸ hc),
    Nat.mul_add, Nat.add_assoc]

theorem tree_climb_loop.spec (t : vrf.Tree) {F : ℕ → ℕ → Bytes} {lo : ℕ} (hF : Grows t F lo) (e : dispatch.Engine)
    (low top : Std.U32) (hlo : lo ≤ low.val) (htop : top.val ≤ 32) (start len : ℕ)
    (hs : (start + len) * 2 ^ (top.val - low.val) ≤ 2 ^ 32)
    (hl : len * 2 ^ (top.val - low.val) < 2 ^ 32) (n : ℕ) :
    ∀ (l : alloc.vec.Vec vrf.Run) (i : Std.U32), i.val + n = top.val → low.val ≤ i.val →
      l.val.length = i.val + 1 - low.val →
      (∀ z, low.val ≤ z → z ≤ i.val →
        RunIs F z (start * 2 ^ (top.val - z)) (len * 2 ^ (top.val - z)) l.val[z - low.val]!) →
      vrf.Tree.climb_loop t e low top l i ⦃ r => LevelsAre F low.val top.val start len r ⦄ := by
  induction n with
  | zero =>
    intro l i hi hlow hlen h
    rw [vrf.Tree.climb_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    obtain hi : i.val = top.val := by omega
    exact ⟨by rw [hlen, hi], fun z h1 h2 ↦ h z h1 (by omega)⟩
  | succ n ih =>
    intro l i hi hlow hlen h
    rw [vrf.Tree.climb_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (U32.sub_spec (by scalar_tac)) fun a ha ↦ ?_
    simp only [lift, bind_ok]
    have hc := to_usize a (by scalar_tac)
    refine WP.spec_bind (vec_index.spec l _ (by omega)) fun r hr ↦ ?_
    have h' := h i.val hlow le_rfl
    rw [show i.val - low.val = (UScalar.cast .Usize a).val by omega, ← hr] at h'
    have e1 (x : ℕ) : x * 2 ^ (top.val - i.val) = 2 * (x * 2 ^ (top.val - (i.val + 1))) := by
      rw [show top.val - i.val = top.val - (i.val + 1) + 1 by omega, pow_succ]; ring
    rw [e1, e1] at h'
    have mono (x : ℕ) : x * 2 ^ (top.val - i.val) ≤ x * 2 ^ (top.val - low.val) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have b1 := mono (start + len)
    have b2 := mono len
    rw [e1] at b1 b2
    rw [Nat.add_mul] at b1
    refine WP.spec_bind (above.spec t hF e i (by omega) (by omega) _ _ (by omega) (by omega) r h') fun x hx ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec l x (by have := usize_max; omega)) fun l' hl' ↦ ?_
    refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
    have hi' : i'.val = i.val + 1 := by simpa using hi'
    refine ih l' i' (by omega) (by omega) (by rw [hl']; simp; omega) fun z h1 h2 ↦ ?_
    rw [hl', getElem!_push]
    by_cases hz : z = i.val + 1
    · rw [ite_eq_left (by omega), hz]; exact hx
    · rw [ite_eq_right (by omega)]; exact h z h1 (by omega)

/-- `climb` gives a run and the heights above it. -/
theorem tree_climb.spec (t : vrf.Tree) {F : ℕ → ℕ → Bytes} {lo : ℕ} (hF : Grows t F lo) (e : dispatch.Engine)
    (low top : Std.U32) (hlo : lo ≤ low.val) (htop : top.val ≤ 32) (hlow : low.val ≤ top.val) (start len : ℕ)
    (hs : (start + len) * 2 ^ (top.val - low.val) ≤ 2 ^ 32)
    (hl : len * 2 ^ (top.val - low.val) < 2 ^ 32) (r : vrf.Run)
    (h : RunIs F low.val (start * 2 ^ (top.val - low.val)) (len * 2 ^ (top.val - low.val)) r) :
    t.climb e r low top ⦃ l => LevelsAre F low.val top.val start len l ⦄ := by
  rw [vrf.Tree.climb]
  simp only [lift, bind_ok]
  refine tree_climb_loop.spec t hF e low top hlo htop start len hs hl (top.val - low.val) _ low (by omega)
    le_rfl ?_ fun z h1 h2 ↦ ?_
  · simp [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice]
  · obtain rfl : z = low.val := by omega
    simpa [alloc.slice.Slice.into_vec, alloc.vec.Vec.val, Array.to_slice] using h

end libxmss.Proofs.Vrf
