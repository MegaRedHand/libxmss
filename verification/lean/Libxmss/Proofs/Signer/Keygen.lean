import Libxmss.Proofs.Signer.Start

/-! # Key generation in steps -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

open Keygen (nodes nodes_length level_length cached.spec)

/-- The nodes after `a` nodes. -/
theorem nodes_add (P S : Bytes) (z a n : ℕ) :
    nodes P S z 0 a ++ nodes P S z a n = nodes P S z 0 (a + n) := by
  simp [nodes, List.range_add, Function.comp_def]

/-- `Keygen::left`: the nodes not made yet. -/
theorem Keygen.left.spec {seed : Array Std.U8 32#usize} {b : Std.U32} {g : signer.Keygen}
    (hg : KeygenHolds g seed b) :
    signer.Keygen.left g
      ⦃ n => n.val = 2 ^ (b.val - min 10 b.val) - g.nodes.val.length ⦄ := by
  have hb := hg.b_le
  rw [signer.Keygen.left, hg.b_eq]
  refine WP.spec_bind (cached.spec b) fun c hc ↦ ?_
  refine WP.spec_bind (U32.sub_spec (by omega)) fun d hd ↦ ?_
  have hd : d.val = b.val - min 10 b.val := by omega
  refine WP.spec_bind (shift_one_usize.spec d (by omega)) fun n hn ↦ ?_
  have := hg.count
  rw [← hd, ← hn] at this ⊢
  refine WP.spec_mono (Usize.sub_spec (by simpa using this)) fun r hr ↦ ?_
  simpa using hr.1

/-- One thread appends the nodes from `j` to `to`. -/
theorem advance_loop0.spec (seed : Array Std.U8 32#usize) (p : Array Std.U8 20#usize)
    (k : dispatch.Engine) (height «to» : Std.U32) (hh : height.val ≤ 10)
    (h : «to».val * 2 ^ height.val ≤ 2 ^ 32)
    (h8 : ∀ j < «to».val, j * 2 ^ height.val + 8 ≤ 2 ^ 32) (n : ℕ)
    (v : alloc.vec.Vec (Array Std.U8 20#usize)) (j : Std.U32) (hn : j.val + n = «to».val)
    (hv : level v = nodes (bytes p.val) (bytes seed.val) height.val 0 j.val) :
    signer.Keygen.advance_loop0 seed p v «to» k height j ⦃ r =>
      level r = nodes (bytes p.val) (bytes seed.val) height.val 0 «to».val ⦄ := by
  induction n generalizing v j with
  | zero =>
    have hlt : ¬ j < «to» := by scalar_tac
    rw [signer.Keygen.advance_loop0, ite_eq_right hlt, WP.spec_ok, hv,
      show j.val = «to».val by omega]
  | succ n ih =>
    have hlt : j < «to» := by scalar_tac
    have hlen : v.val.length = j.val := by rw [← level_length, hv, nodes_length]
    rw [signer.Keygen.advance_loop0, ite_eq_left hlt]
    refine WP.spec_bind (root.spec k p seed height j hh (h8 _ (by omega))
      ((Nat.mul_le_mul_right _ (by omega)).trans h)) fun a ha ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec v a (by scalar_tac)) fun v1 hv1 ↦ ?_
    refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun j1 hj1 ↦ ?_
    have hj1 : j1.val = j.val + 1 := by simpa using hj1
    refine ih v1 j1 (by omega) ?_
    rw [hj1, ← nodes_add, ← hv, level, hv1, List.map_append, List.map_singleton, ha]
    rfl

/-- The nodes that the threads made go to the end. -/
theorem advance_loop1.spec (l v : Hashes) (n : ℕ) (i : Std.Usize) (hn : i.val + n = l.val.length)
    (hm : v.val.length + n ≤ Usize.max) :
    signer.Keygen.advance_loop1 v l i ⦃ r => r.val = v.val ++ l.val.drop i.val ⦄ := by
  induction n generalizing v i with
  | zero =>
    have hlt : ¬ i < alloc.vec.Vec.len l := by scalar_tac
    rw [signer.Keygen.advance_loop1, ite_eq_right hlt, WP.spec_ok,
      List.drop_eq_nil_of_le (by omega), List.append_nil]
  | succ n ih =>
    have hlt : i < alloc.vec.Vec.len l := by scalar_tac
    have hi : i.val < l.val.length := by omega
    rw [signer.Keygen.advance_loop1, ite_eq_left hlt]
    simp only [alloc.vec.Vec.index_slice_index]
    refine WP.spec_bind (alloc.vec.Vec.index_usize_spec l i hi) fun a ha ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec v a (by scalar_tac)) fun v1 hv1 ↦ ?_
    refine WP.spec_bind (Usize.add_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
    have hi1 : i1.val = i.val + 1 := by simpa using hi1
    refine WP.spec_mono (ih v1 i1 (by omega) (by rw [hv1]; simp; omega)) fun r hr ↦ ?_
    rw [hr, hv1, hi1, List.append_assoc, List.singleton_append, List.drop_eq_getElem_cons hi, ha]

/-- Making more nodes keeps them right: `count` more, or all that are left. -/
theorem Keygen.advance.spec (seed : Array Std.U8 32#usize) (b : Std.U32) (g : signer.Keygen)
    (hg : KeygenHolds g seed b) (count threads : Std.Usize)
    (hp : threads.val ≤ 1 ∨ ParallelRoots) :
    signer.Keygen.advance g count threads ⦃ g' => KeygenHolds g' seed b ∧
      g'.nodes.val.length =
        min (g.nodes.val.length + count.val) (2 ^ (b.val - min 10 b.val)) ⦄ := by
  have hb := hg.b_le
  have hcount := hg.count
  have hN : 2 ^ (b.val - min 10 b.val) ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hfit : 2 ^ (b.val - min 10 b.val) * 2 ^ min 10 b.val ≤ 2 ^ 32 := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h8 : ∀ j < 2 ^ (b.val - min 10 b.val), j * 2 ^ min 10 b.val + 8 ≤ 2 ^ 32 :=
    fun j hj ↦ (node_bounds hb hj).1
  generalize hNe : 2 ^ (b.val - min 10 b.val) = N at *
  rw [signer.Keygen.advance]
  simp only [lift, bind_ok, dispatch.Engine.detect]
  have hfrom : (UScalar.cast .U32 (alloc.vec.Vec.len g.nodes)).val = g.nodes.val.length := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by simp; omega)]; simp
  generalize UScalar.cast .U32 (alloc.vec.Vec.len g.nodes) = from' at hfrom ⊢
  refine WP.spec_bind (Keygen.left.spec hg) fun left hleft ↦ ?_
  rw [hNe] at hleft
  refine WP.spec_bind (Pₘ := fun c : Std.Usize ↦
      c.val = min count.val (N - g.nodes.val.length)) ?_ fun c hc ↦ ?_
  · by_cases h : count < left
    · rw [ite_eq_left h, WP.spec_ok]; scalar_tac
    · rw [ite_eq_right h, WP.spec_ok]; scalar_tac
  have hcast : (UScalar.cast .U32 c).val = c.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U32 c (by simp; omega)
  refine WP.spec_bind (U32.add_spec (by rw [hcast]; scalar_tac)) fun to' hto ↦ ?_
  have hto : to'.val = min (g.nodes.val.length + count.val) N := by
    rw [hto, hcast, hfrom, hc]; omega
  refine WP.spec_bind (cached.spec g.b) fun height hh ↦ ?_
  rw [hg.b_eq] at hh
  have hto1 : to'.val * 2 ^ height.val ≤ 2 ^ 32 := by
    rw [hh]; exact (Nat.mul_le_mul_right _ (by omega)).trans hfit
  have hto8 : ∀ j < to'.val, j * 2 ^ height.val + 8 ≤ 2 ^ 32 := by
    rw [hh]; exact fun j hj ↦ h8 j (by omega)
  have hv : level g.nodes = nodes (bytes g.p.val) (bytes g.seed.val) height.val 0 from'.val := by
    rw [hg.nodes, hg.seed_eq, hh, hfrom]
  have done : ∀ v : alloc.vec.Vec (Array Std.U8 20#usize),
      level v = nodes (bytes g.p.val) (bytes g.seed.val) height.val 0 to'.val →
      KeygenHolds { g with nodes := v } seed b ∧
        v.val.length = min (g.nodes.val.length + count.val) N := by
    intro v hv
    have hl : v.val.length = to'.val := by rw [← level_length, hv, nodes_length]
    refine ⟨⟨hg.seed_eq, hg.b_eq, hb, hg.values, ?_, ?_⟩, hl.trans hto⟩
    · rw [hNe]; simp only; omega
    · simp only [hv, hl, hh, hg.seed_eq]
  by_cases ht : threads ≤ 1#usize
  · rw [ite_eq_left ht]
    refine WP.spec_bind (advance_loop0.spec g.seed g.p _ height to' (by omega) hto1 hto8
      (to'.val - from'.val) g.nodes from' (by omega) hv) fun v hv ↦ ?_
    rw [WP.spec_ok]
    exact done v hv
  · rw [ite_eq_right ht]
    have hp : ParallelRoots := hp.resolve_left (by scalar_tac)
    refine WP.spec_bind (hp threads g.p g.seed height from' to' (by scalar_tac)
      (by omega) (by omega) (by omega) hto1 hto8)
      fun l hl ↦ ?_
    have hll : l.val.length = to'.val - from'.val := by rw [← level_length, hl, nodes_length]
    refine WP.spec_bind (advance_loop1.spec l g.nodes l.val.length 0#usize (by simp) (by omega))
      fun v hv' ↦ ?_
    rw [WP.spec_ok]
    refine done v ?_
    have : level v = level g.nodes ++ level l := by simp [level, hv']
    rw [this, hv, hl, nodes_add, Nat.add_sub_cancel' (by omega)]

theorem Keygen.signer.spec (seed : Array Std.U8 32#usize) (b : Std.U32) (g : signer.Keygen)
    (hg : KeygenHolds g seed b) (next : Std.U64) :
    signer.Keygen.signer g next ⦃ r =>
      if g.nodes.val.length = 2 ^ (b.val - min 10 b.val) then
        ∃ pk s, r.1 = some (pk, s) ∧ Valid s.key ∧ s.next = next ∧ s.first = none ∧
          s.threads.val = 1 ∧ s.engine = dispatch.detected ∧ ∃ h : b.val < Spec.H + 1,
          (bytes pk.val, secretKey s.key) = run (Spec.keygen (bytes seed.val) ⟨b.val, h⟩)
      else r.1 = none ⦄ := by
  have hb := hg.b_le
  have hcount := hg.count
  rw [signer.Keygen.signer]
  refine WP.spec_bind (Keygen.left.spec hg) fun left hleft ↦ ?_
  by_cases hn : g.nodes.val.length = 2 ^ (b.val - min 10 b.val)
  swap
  · have h : left > 0#usize := by scalar_tac
    rw [ite_eq_left h, WP.spec_ok, ite_eq_right hn]
  have h : ¬ left > 0#usize := by scalar_tac
  simp only [ite_eq_right h, ite_eq_left hn]
  have hnodes := hg.nodes
  rw [hn] at hnodes
  rw [hg.seed_eq, hg.b_eq]
  refine WP.spec_bind (assemble.spec seed b hb g.p g.prf hg.values g.nodes hnodes) ?_
  rintro ⟨pk, key⟩ ⟨hkey, hrun⟩
  simp only [signer.Signer.new, dispatch.Engine.detect, bind_ok]
  refine (WP.spec_ok _).2 ?_
  exact ⟨pk, _, rfl, hkey, rfl, rfl, rfl, rfl, by simp [Spec.H]; omega, hrun⟩

/-- The key is the specification's, however its generation was cut into steps. -/
theorem Keygen.finish.spec (seed : Array Std.U8 32#usize) (b : Std.U32) (g : signer.Keygen)
    (hg : KeygenHolds g seed b) (next : Std.U64) :
    signer.Keygen.finish g next ⦃ o =>
      if g.nodes.val.length = 2 ^ (b.val - min 10 b.val) then
        ∃ pk s, o = some (pk, s) ∧ Valid s.key ∧ s.next = next ∧ s.first = none ∧
          s.threads.val = 1 ∧ s.engine = dispatch.detected ∧ ∃ h : b.val < Spec.H + 1,
          (bytes pk.val, secretKey s.key) = run (Spec.keygen (bytes seed.val) ⟨b.val, h⟩)
      else o = none ⦄ := by
  rw [signer.Keygen.finish]
  refine WP.spec_bind (Keygen.signer.spec seed b g hg next) ?_
  rintro ⟨o, _⟩ h
  exact (WP.spec_ok _).2 h

end libxmss.Proofs
