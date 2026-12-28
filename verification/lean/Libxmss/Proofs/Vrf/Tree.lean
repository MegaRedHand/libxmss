import Libxmss.Proofs.Signer.Root
import Libxmss.Proofs.Vrf.Runs

/-! # leanVRF: any nodes of the tree, from the seed -/

open Aeneas Aeneas.Std Result
open leanXMSS libxmss.Proofs.Hash
open leanXMSS.Spec (Bytes)
open LeanVrf hiding Bytes

namespace libxmss.Proofs.Vrf

theorem LevelsAre.node {F : ℕ → ℕ → Bytes} {low top start len : ℕ} {l : alloc.vec.Vec vrf.Run}
    (h : LevelsAre F low top start len l) (z : Std.Usize) (i : Std.U64) (h0 : low + z.val ≤ top)
    (h1 : start * 2 ^ (top - (low + z.val)) ≤ i.val)
    (h2 : i.val < (start + len) * 2 ^ (top - (low + z.val)))
    (hl : len * 2 ^ (top - (low + z.val)) < 2 ^ 32) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice vrf.Run) l z ⦃ r =>
      r.node i ⦃ x => bytes x.val = F (low + z.val) i.val ⦄ ⦄ := by
  refine WP.spec_mono (vec_index.spec l z (by rw [h.length]; omega)) fun r hr ↦ ?_
  have := h.run (low + z.val) (by omega) h0
  rw [Nat.add_sub_cancel_left, ← hr] at this
  exact Run.node.spec this i h1 (by rwa [← Nat.add_mul]) hl

theorem BATCH_LOG_val : vrf_lanes.BATCH_LOG.val = 10 := by rw [vrf_lanes.BATCH_LOG]; rfl

/-- `leaves` gives the heights 0 to `top` below a node, and one secret below it. -/
theorem tree_leaves.spec (t : vrf.Tree) (ht : t.first.val ≤ t.last.val) (e : dispatch.Engine)
    (top : Std.U32) (i : Std.U64) (wanted : Std.Usize) (htop : top.val ≤ 10)
    (hi : (i.val + 1) * 2 ^ top.val ≤ 2 ^ 32) (hw : wanted.val < 2 ^ top.val) :
    t.leaves e top i wanted ⦃ r =>
      bytes r.1.val = secret (bytes t.seed.val) (i.val * 2 ^ top.val + wanted.val) ∧
        LevelsAre (nodeOf t) 0 top.val i.val 1 r.2 ⦄ := by
  rw [vrf.Tree.leaves]
  have hp : 2 ^ top.val ≤ 1024 := Nat.pow_le_pow_right (by decide) htop
  have hB := BATCH_LOG_val
  rw [Nat.succ_mul] at hi
  refine WP.spec_bind (shl64.spec i top (by omega) (by omega)) fun start hs ↦ ?_
  refine WP.spec_bind (shr64.spec start _ (by omega)) fun batch hb ↦ ?_
  rw [hB] at hb
  refine WP.spec_bind (shl64.spec batch _ (by omega) (by rw [hB]; omega)) fun b hb' ↦ ?_
  rw [hB] at hb'
  refine WP.spec_bind (U64.sub_spec (by scalar_tac)) fun d hd ↦ ?_
  simp only [lift, bind_ok]
  have hd' : d.val = start.val % 1024 := by omega
  have hc := to_usize d (by omega)
  refine WP.spec_bind (shift_one_usize.spec top (by omega)) fun n hn ↦ ?_
  -- The slots below the node are in one batch.
  have hin : start.val % 1024 + 2 ^ top.val ≤ 1024 := by
    obtain ⟨k, hk⟩ : 2 ^ top.val ∣ 1024 := pow_dvd_pow 2 htop
    have h1 : start.val % 1024 = 2 ^ top.val * (i.val % k) := by
      rw [hs, hk, Nat.mul_comm i.val, Nat.mul_mod_mul_left]
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
    rw [h1, ← Nat.mul_succ]
    exact (Nat.mul_le_mul_left _ (Nat.mod_lt _ hk0)).trans hk.ge
  refine WP.spec_bind (leaf_run.spec e t.seed batch _ n wanted (by omega) (by omega) (by omega)) ?_
  rintro ⟨x, v⟩ ⟨h1, h2, h3⟩
  have hsum : 1024 * batch.val + (UScalar.cast .Usize d).val = i.val * 2 ^ top.val := by omega
  rw [hsum] at h1 h3
  refine WP.spec_bind (prune.spec t (nodeOf t) 0#u32 (by simp) (fun _ h ↦ node_outside ht h) ⟨start, v⟩ start.val (2 ^ top.val) (by omega)
    rfl (by rw [h2, hn]) fun j hj hcov ↦ ?_) fun r hr ↦ ?_
  · rw [h3 j (by omega), ← hs]
    exact (node_leaf ht hcov).symm
  have h0 : (0#u32 : Std.U32).val = 0 := rfl
  refine WP.spec_bind (tree_climb.spec t (grows_node ht 0) e 0#u32 top (Nat.zero_le _) (by omega) (by simp) i.val 1
    (by rw [h0, Nat.sub_zero, Nat.succ_mul]; omega) (by rw [h0, Nat.sub_zero]; omega) r
    (by rw [h0, Nat.sub_zero, Nat.one_mul, ← hs]; exact hr)) fun l hl ↦ ?_
  exact (WP.spec_ok _).2 ⟨h1, hl⟩

theorem batch_root.spec (t : vrf.Tree) (ht : t.first.val ≤ t.last.val) (e : dispatch.Engine)
    (i : Std.U64) (hi : i.val < 2 ^ 22) :
    t.batch_root e i ⦃ r => bytes r.val = nodeOf t 10 i.val ⦄ := by
  rw [vrf.Tree.batch_root]
  have hB := BATCH_LOG_val
  refine WP.spec_bind (outside.spec t _ i (by omega)) fun b hb ↦ ?_
  rw [hB] at hb
  by_cases hc : Covers t 10 i.val
  · have : b = false := by simpa [hc] using hb
    subst this
    rw [ite_eq_right (by simp)]
    refine WP.spec_bind (tree_leaves.spec t ht e _ i 0#usize (by omega) (by rw [hB]; omega)
      (by rw [hB]; decide)) ?_
    rintro ⟨x, l⟩ ⟨-, hl⟩
    rw [hB] at hl
    simp only [lift, bind_ok]
    have hc := to_usize vrf_lanes.BATCH_LOG (by omega)
    rw [hB] at hc
    have := hl.node (UScalar.cast .Usize vrf_lanes.BATCH_LOG) i (by omega) (by rw [hc]; simp)
      (by rw [hc]; simp) (by rw [hc]; simp)
    rw [hc, Nat.zero_add] at this
    exact WP.spec_bind this fun r hr ↦ hr
  · have : b = true := by simpa [hc] using hb
    subst this
    rw [ite_eq_left rfl]
    refine WP.spec_mono (surrogate.spec t _ i (by omega)) fun r hr ↦ ?_
    rw [hr, hB, node_outside ht hc]

/-- The nodes made so far, from `start` on. -/
def Made (t : vrf.Tree) (z start : ℕ) (v : Values) : Prop :=
  ∀ j < v.val.length, bytes v.val[j]!.val = nodeOf t z (start + j)

theorem Made.push {t : vrf.Tree} {z start : ℕ} {v w : Values} {x : Value}
    (h : Made t z start v) (hw : w.val = v.val ++ [x])
    (hx : bytes x.val = nodeOf t z (start + v.val.length)) : Made t z start w := by
  intro j hj
  rw [hw] at hj ⊢
  rw [getElem!_push]
  by_cases h' : j = v.val.length
  · rw [ite_eq_left h', h', hx]
  · rw [ite_eq_right h']
    simp only [List.length_append, List.length_singleton] at hj
    exact h j (by omega)

theorem batches_inner.spec (t : vrf.Tree) (ht : t.first.val ≤ t.last.val) (e : dispatch.Engine)
    (w : Std.Usize) (hw : e.width = ok w) (hw8 : w.val ≤ 8) (stop : Std.U64)
    (hstop : stop.val ≤ 2 ^ 22) (roots : Array Value 8#usize) (start b0 : ℕ)
    (hr : ∀ k < w.val, bytes roots.val[k]!.val = pyNode (bytes t.seed.val) 10 (b0 + k)) (n : ℕ) :
    ∀ (v : Values) (b : Std.U64) (k : Std.Usize), k.val + n = w.val → b.val = b0 + k.val →
      b.val ≤ stop.val → start + v.val.length = b.val → Made t 10 start v →
      (k.val = 0 → b.val < stop.val ∧ t.first.val ≤ b.val * 2 ^ 10 ∧
        (b.val + 1) * 2 ^ 10 ≤ t.last.val + 1) →
      vrf.Tree.batches_loop0_loop0 t.seed t.first t.last e stop v b roots k ⦃ r =>
        b.val ≤ r.2.val ∧ (k.val = 0 → 0 < w.val → b.val < r.2.val) ∧ r.2.val ≤ stop.val ∧
          start + r.1.val.length = r.2.val ∧ Made t 10 start r.1 ⦄ := by
  have hB := BATCH_LOG_val
  induction n with
  | zero =>
    intro v b k hk hb hbs hv hm h0
    rw [vrf.Tree.batches_loop0_loop0, hw]
    simp only [bind_ok]
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨le_rfl, fun _ _ ↦ by omega, hbs, hv, hm⟩
  | succ n ih =>
    intro v b k hk hb hbs hv hm h0
    rw [vrf.Tree.batches_loop0_loop0, hw]
    simp only [bind_ok]
    rw [ite_eq_left (by scalar_tac)]
    by_cases hlt : b < stop
    swap
    · rw [ite_eq_right hlt, WP.spec_ok]
      exact ⟨le_rfl, fun h _ ↦ absurd (h0 h).1 (by scalar_tac), hbs, hv, hm⟩
    rw [ite_eq_left hlt]
    have hlt : b.val < stop.val := by scalar_tac
    refine WP.spec_bind (inside.spec t _ b (by omega) (by rw [hB]; omega)) fun c hc ↦ ?_
    rw [hB] at hc
    by_cases hin : c = true
    swap
    · rw [ite_eq_right hin, WP.spec_ok]
      exact ⟨le_rfl, fun h _ ↦ absurd (hc.2 (h0 h).2) hin, hbs, hv, hm⟩
    rw [ite_eq_left hin]
    obtain ⟨h1, h2⟩ := hc.1 hin
    refine WP.spec_bind (index.spec roots k (by simp; omega)) fun x hx ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec v x (by have := usize_max; omega)) fun v' hv' ↦ ?_
    refine WP.spec_bind (U64.add_spec (by scalar_tac)) fun b' hb' ↦ ?_
    refine WP.spec_bind (Usize.add_spec (by scalar_tac)) fun k' hk' ↦ ?_
    have hb' : b'.val = b.val + 1 := by simpa using hb'
    have hk' : k'.val = k.val + 1 := by simpa using hk'
    refine WP.spec_mono (ih v' b' k' (by omega) (by omega) (by omega) (by rw [hv']; simp; omega)
      (hm.push hv' ?_) (fun h ↦ by omega)) fun r hr' ↦ ⟨by omega, fun _ _ ↦ by omega, hr'.2.2⟩
    rw [hx, hr _ (by omega), hv, node_inside ht 10 _ h1 h2, hb]

theorem width_pos (e : dispatch.Engine) :
    ∃ w, e.width = ok w ∧ 0 < w.val ∧ w.val ≤ 8 := by
  obtain ⟨S, _, L, K, R⟩ := Engine.cases e
  obtain ⟨w, hw, h⟩ := exists_ok R.width
  exact ⟨w, hw, h ▸ K.width_pos, h ▸ K.width_le⟩

theorem batches_loop.spec (t : vrf.Tree) (ht : t.first.val ≤ t.last.val) (e : dispatch.Engine)
    (stop : Std.U64) (hstop : stop.val ≤ 2 ^ 22) (start : ℕ) (n : ℕ) :
    ∀ (v : Values) (b : Std.U64), stop.val - b.val ≤ n → b.val ≤ stop.val →
      start + v.val.length = b.val → Made t 10 start v →
      vrf.Tree.batches_loop0 t e stop v b ⦃ r => r.1 = t ∧ start + r.2.val.length = stop.val ∧
        Made t 10 start r.2 ⦄ := by
  have hB := BATCH_LOG_val
  obtain ⟨w, hw, hw0, hw8⟩ := width_pos e
  induction n with
  | zero =>
    intro v b hn hbs hv hm
    rw [vrf.Tree.batches_loop0, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨rfl, by simp only; omega, hm⟩
  | succ n ih =>
    intro v b hn hbs hv hm
    rw [vrf.Tree.batches_loop0]
    by_cases hlt : b < stop
    swap
    · rw [ite_eq_right hlt, WP.spec_ok]
      exact ⟨rfl, by scalar_tac, hm⟩
    rw [ite_eq_left hlt]
    have hlt : b.val < stop.val := by scalar_tac
    refine WP.spec_bind (inside.spec t _ b (by omega) (by rw [hB]; omega)) fun c hc ↦ ?_
    rw [hB] at hc
    by_cases hin : c = true
    · rw [ite_eq_left hin]
      refine WP.spec_bind (roots.spec e t.seed b (by omega)) fun r hr ↦ ?_
      refine WP.spec_bind (batches_inner.spec t ht e w hw hw8 stop hstop r start b.val (hr w hw) w.val
        v b 0#usize (by simp) (by simp) hbs hv hm fun _ ↦ ⟨hlt, hc.1 hin⟩) ?_
      rintro ⟨v', b'⟩ ⟨-, h1, h2, h3, h4⟩
      have h1 := h1 rfl hw0
      exact ih v' b' (by simp only at h1; omega) h2 h3 h4
    · rw [ite_eq_right hin]
      refine WP.spec_bind (batch_root.spec t ht e b (by omega)) fun x hx ↦ ?_
      refine WP.spec_bind (alloc.vec.Vec.push_spec v x (by have := usize_max; omega)) fun v' hv' ↦ ?_
      refine WP.spec_bind (U64.add_spec (by scalar_tac)) fun b' hb' ↦ ?_
      have hb' : b'.val = b.val + 1 := by simpa using hb'
      exact ih v' b' (by omega) (by omega) (by rw [hv']; simp; omega) (hm.push hv' (by rw [hx, hv]))

/-- `batches` gives the heights 10 to `top` below some nodes. -/
theorem batches.spec (t : vrf.Tree) (ht : t.first.val ≤ t.last.val) (e : dispatch.Engine)
    (top : Std.U32) (a b : Std.U64) (h10 : 10 ≤ top.val) (htop : top.val ≤ 32) (hab : a.val ≤ b.val)
    (hb : b.val * 2 ^ top.val ≤ 2 ^ 32) :
    t.batches e top a b ⦃ l => LevelsAre (nodeOf t) 10 top.val a.val (b.val - a.val) l ⦄ := by
  have hB := BATCH_LOG_val
  rw [vrf.Tree.batches]
  refine WP.spec_bind (U32.sub_spec (by omega)) fun d hd ↦ ?_
  have hd : d.val = top.val - 10 := by omega
  have hb' : b.val * 2 ^ (top.val - 10) ≤ 2 ^ 22 := by
    have e : 2 ^ top.val = 2 ^ (top.val - 10) * 2 ^ 10 := by
      rw [← pow_add]; congr 1; omega
    rw [e, ← Nat.mul_assoc] at hb
    omega
  have ha' : a.val * 2 ^ (top.val - 10) ≤ b.val * 2 ^ (top.val - 10) := Nat.mul_le_mul_right _ hab
  refine WP.spec_bind (shl64.spec a d (by omega) (by rw [hd]; omega)) fun start hs ↦ ?_
  refine WP.spec_bind (shl64.spec b d (by omega) (by rw [hd]; omega)) fun stop he ↦ ?_
  rw [hd] at hs he
  refine WP.spec_bind (batches_loop.spec t ht e stop (by omega) start.val stop.val
    (alloc.vec.Vec.new _) start (by omega) (by omega) (by simp) (fun j hj ↦ by simp at hj)) ?_
  rintro ⟨t', v⟩ ⟨rfl, h1, h2⟩
  have hsub : (b.val - a.val) * 2 ^ (top.val - 10) = stop.val - start.val := by
    rw [Nat.sub_mul, he, hs]
  have := tree_climb.spec t' (grows_node ht 0) e vrf_lanes.BATCH_LOG top (Nat.zero_le _) htop (by omega) a.val (b.val - a.val)
    (by rw [hB, Nat.add_sub_cancel' hab]; omega) (by rw [hB, hsub]; omega) ⟨start, v⟩
    (by rw [hB, hsub, ← hs]; exact ⟨rfl, by simp only at h1 ⊢; omega, fun j hj ↦ h2 j (by omega)⟩)
  rwa [hB] at this

/-- `append` puts one vector after the other. -/
theorem vrf_append.spec (v : Values) (s : Slice Value)
    (h : v.val.length + s.val.length < 2 ^ 32) :
    vrf.append v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  suffices H : ∀ (n : ℕ) (r : Values) (i : Std.Usize), i.val + n = s.val.length →
      r.val = v.val ++ s.val.take i.val → vrf.append_loop r s i ⦃ r => r.val = v.val ++ s.val ⦄ from
    H s.val.length v 0#usize (by simp) (by simp)
  intro n
  induction n with
  | zero =>
    intro r i hi hr
    rw [vrf.append_loop, ite_eq_right (by scalar_tac), WP.spec_ok, hr,
      List.take_of_length_le (by omega)]
  | succ n ih =>
    intro r i hi hr
    have hl : i.val < s.val.length := by omega
    rw [vrf.append_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (Slice.index_usize_spec s i hl) fun x hx ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec r x (by
      rw [hr]; have := usize_max; simp; omega)) fun r' hr' ↦ ?_
    refine WP.spec_bind (Usize.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
    have hi' : i'.val = i.val + 1 := by simpa using hi'
    refine ih r' i' (by omega) ?_
    rw [hr', hr, hi', List.take_succ_eq_append_getElem hl, hx, List.append_assoc]

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-- `nodes` gives the nodes `a` to `b - 1` of height `z`. -/
theorem tree_nodes.spec (t : vrf.Tree) (ht : t.first.val ≤ t.last.val) (e : dispatch.Engine)
    (z : Std.U32) (a b : Std.U64) (hz : z.val ≤ 32) (hab : a.val ≤ b.val)
    (hb : b.val * 2 ^ z.val ≤ 2 ^ 32) (hn : b.val - a.val < 2 ^ 32) :
    t.nodes e z a b ⦃ r => r.val.length = b.val - a.val ∧ Made t z.val a.val r ⦄ := by
  have hB := BATCH_LOG_val
  rw [vrf.Tree.nodes]
  by_cases h : z < vrf_lanes.BATCH_LOG
  · have h : z.val < 10 := by scalar_tac
    rw [ite_eq_left (by scalar_tac)]
    suffices H : ∀ (n : ℕ) (v : Values) (i : Std.U64), i.val + n = b.val →
        a.val + v.val.length = i.val → Made t z.val a.val v →
        vrf.Tree.nodes_loop t e z b v i ⦃ r => r.val.length = b.val - a.val ∧
          Made t z.val a.val r ⦄ from
      H (b.val - a.val) _ a (by omega) (by simp) (fun j hj ↦ by simp at hj)
    intro n
    induction n with
    | zero =>
      intro v i hi hv hm
      rw [vrf.Tree.nodes_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
      exact ⟨by omega, hm⟩
    | succ n ih =>
      intro v i hi hv hm
      rw [vrf.Tree.nodes_loop, ite_eq_left (by scalar_tac)]
      have hle : (i.val + 1) * 2 ^ z.val ≤ 2 ^ 32 :=
        (Nat.mul_le_mul_right _ (by omega)).trans hb
      refine WP.spec_bind (tree_leaves.spec t ht e z i 0#usize (by omega) hle (Nat.two_pow_pos _)) ?_
      rintro ⟨x, l⟩ ⟨-, hl⟩
      simp only [lift, bind_ok]
      have hc := to_usize z (by omega)
      have hnode := hl.node (UScalar.cast .Usize z) i (by omega) (by rw [hc]; simp)
        (by rw [hc]; simp) (by rw [hc]; simp)
      rw [hc, Nat.zero_add] at hnode
      refine WP.spec_bind hnode fun r hr ↦ ?_
      refine WP.spec_bind hr fun x hx ↦ ?_
      refine WP.spec_bind (alloc.vec.Vec.push_spec v x (by have := usize_max; omega)) fun v' hv' ↦ ?_
      refine WP.spec_bind (U64.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
      have hi' : i'.val = i.val + 1 := by simpa using hi'
      exact ih v' i' (by omega) (by rw [hv']; simp; omega) (hm.push hv' (by rw [hx, hv]))
  · have h : 10 ≤ z.val := by scalar_tac
    rw [ite_eq_right (by scalar_tac)]
    refine WP.spec_bind (batches.spec t ht e z a b h hz hab hb) fun l hl ↦ ?_
    refine WP.spec_bind (U32.sub_spec (by omega)) fun d hd ↦ ?_
    simp only [lift, bind_ok]
    have hc := to_usize d (by omega)
    refine WP.spec_bind (vec_index.spec l _ (by rw [hl.length]; omega)) fun r hr ↦ ?_
    have h' := hl.run z.val h le_rfl
    rw [show z.val - 10 = (UScalar.cast .Usize d).val by omega, ← hr, Nat.sub_self, pow_zero,
      Nat.mul_one, Nat.mul_one] at h'
    refine WP.spec_mono (vrf_append.spec _ _ (by rw [deref_val, h'.length]; simpa using hn))
      fun x hx ↦ ?_
    rw [deref_val] at hx
    have hx : x.val = r.nodes.val := by simpa using hx
    rw [Made, hx, h'.length]
    exact ⟨rfl, h'.value⟩

end libxmss.Proofs.Vrf
