import Libxmss.Proofs.Keygen.Nodes

/-! # The levels that the Rust key generation keeps are the specification's -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.Keygen

theorem level_length (l : alloc.vec.Vec (Array Std.U8 20#usize)) :
    (level l).length = l.val.length := by simp [level]

/-- The first node of a Rust level. -/
theorem head.spec (l : alloc.vec.Vec (Array Std.U8 20#usize)) (x : Bytes) (h : level l = [x]) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8 20#usize)) l 0#usize
      ⦃ r => bytes r.val = x ⦄ := by
  have hl : 0 < l.val.length := by rw [← level_length, h]; simp
  rw [alloc.vec.Vec.index_slice_index]
  refine WP.spec_mono (alloc.vec.Vec.index_usize_spec l 0#usize hl) fun r hr ↦ ?_
  have := congrArg (fun l ↦ l[0]?) h
  simp only [level, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some,
    List.getElem?_cons_zero, Option.some.injEq] at this
  rw [hr]
  exact this

/-- `1 << n`, for a small `n`. -/
theorem shift_one.spec (n : Std.U32) (h : n.val < 32) :
    (1#u32 <<< n) ⦃ r => r.val = 2 ^ n.val ⦄ := by
  refine WP.spec_mono (U32.ShiftLeft_spec 1#u32 n (by simpa using h)) fun r hr ↦ ?_
  have : 2 ^ n.val < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) h
  rw [hr.1, Nat.shiftLeft_eq, U32.size, U32.numBits]
  simpa using Nat.mod_eq_of_lt this

/-- The level above some nodes. -/
theorem above.spec (p : Array Std.U8 20#usize) (S : Bytes) (z first : Std.U32) (y n : ℕ)
    (low : alloc.vec.Vec (Array Std.U8 20#usize)) (hz : z.val = y + 1)
    (hl : level low = nodes (bytes p.val) S y (2 * first.val) (2 * n)) (h : first.val + n ≤ 2 ^ 32) :
    tree.level_above p z first (alloc.vec.Vec.deref low)
      ⦃ r => level r = nodes (bytes p.val) S (y + 1) first.val n ⦄ := by
  have hv : (alloc.vec.Vec.deref low).val = low.val := by simp [alloc.vec.Vec.deref]
  have hd : (alloc.vec.Vec.deref low).val.map (fun x ↦ bytes x.val) = level low := by rw [hv, level]
  have hn : (alloc.vec.Vec.deref low).length = 2 * n := by
    have := congrArg List.length hl
    rw [nodes_length, level_length] at this
    rw [Slice.length, hv, this]
  refine WP.spec_mono (level_above.spec p z first _ (by rw [hn]; omega)) fun r hr ↦ ?_
  rw [hd, hl, run_mapM, nodes_length, hz, nodes_above _ _ _ _ _ _ rfl,
    Nat.mul_div_cancel_left _ (by decide)] at hr
  exact hr

/-- The loop from level `z` on ends at the root of the subtree. -/
theorem subtree_root_loop.spec (p : Array Std.U8 20#usize) (S : Bytes) (height first : Std.U32)
    (j : ℕ) (hf : first.val = j * 2 ^ height.val) (h : (j + 1) * 2 ^ height.val ≤ 2 ^ 32)
    (hh : height.val < 32) (n : ℕ) (l : alloc.vec.Vec (Array Std.U8 20#usize)) (z : Std.U32)
    (hz : z.val + n = height.val) (hl : level l = nodes (bytes p.val) S z.val (j * 2 ^ n) (2 ^ n)) :
    tree.subtree_root_loop p height first l z
      ⦃ r => level r = [node (bytes p.val) S height.val j] ⦄ := by
  induction n generalizing l z with
  | zero =>
    have hlt : ¬ z < height := by scalar_tac
    rw [tree.subtree_root_loop, ite_eq_right hlt, WP.spec_ok, hl, show z.val = height.val by omega]
    simp [nodes]
  | succ n ih =>
    have hlt : z < height := by scalar_tac
    rw [tree.subtree_root_loop, ite_eq_left hlt]
    refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun z1 hz1 ↦ ?_
    have hz1 : z1.val = z.val + 1 := by simpa using hz1
    refine WP.spec_bind (U32.ShiftRight_spec first z1 (by scalar_tac)) fun i hi ↦ ?_
    have hi : i.val = j * 2 ^ n := by
      rw [hi.1, Nat.shiftRight_eq_div_pow, hf, show height.val = n + z1.val by omega, pow_add,
        ← mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    have hle : i.val + 2 ^ n ≤ 2 ^ 32 := by
      rw [hi, ← Nat.succ_mul]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))).trans h
    refine WP.spec_bind (above.spec p S z1 i z.val (2 ^ n) l hz1 (by
      rw [hl, hi, pow_succ]; congr 1 <;> ring) hle) fun l1 hl1 ↦ ?_
    exact ih l1 z1 (by omega) (by rw [hl1, hz1, hi])

/-- The Rust subtree root is the node of the tree. -/
theorem subtree_root.spec (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize)
    (height j : Std.U32) (hh : height.val < 32) (h : (j.val + 1) * 2 ^ height.val ≤ 2 ^ 32) :
    tree.subtree_root p seed height j
      ⦃ r => bytes r.val = node (bytes p.val) (bytes seed.val) height.val j.val ⦄ := by
  have hp := Nat.two_pow_pos height.val
  rw [tree.subtree_root]
  refine WP.spec_bind (U32.ShiftLeft_spec j height (by simpa using hh)) fun first hf ↦ ?_
  have hf : first.val = j.val * 2 ^ height.val := by
    rw [hf.1, Nat.shiftLeft_eq, U32.size, U32.numBits]
    refine Nat.mod_eq_of_lt ?_
    rw [Nat.succ_mul] at h
    simp only [UScalarTy.numBits]
    omega
  refine WP.spec_bind (shift_one.spec height hh) fun i hi ↦ ?_
  refine WP.spec_bind (leaves.spec p seed first i (by rw [hf, hi, ← Nat.succ_mul]; exact h))
    fun l hl ↦ ?_
  refine WP.spec_bind (subtree_root_loop.spec p (bytes seed.val) height first j.val hf h hh
    height.val l 0#u32 (by simp) (by rw [hl, run_mapM, hf, hi]; rfl)) fun l1 hl1 ↦ ?_
  exact head.spec l1 _ hl1

/-- The loop makes every node of level `c`, for the leaf indices below `2^b`. -/
theorem kept_level_loop.spec (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize) (b c : Std.U32)
    (hb : b.val ≤ 32) (hc : c.val ≤ b.val) (hc' : c.val < 32) (hbc : b.val - c.val < 32) (n : ℕ)
    (l : alloc.vec.Vec (Array Std.U8 20#usize)) (j : Std.U32) (hj : j.val + n = 2 ^ (b.val - c.val))
    (hl : level l = nodes (bytes p.val) (bytes seed.val) c.val 0 j.val) :
    scheme.kept_level_loop p seed b c l j ⦃ r =>
      level r = nodes (bytes p.val) (bytes seed.val) c.val 0 (2 ^ (b.val - c.val)) ⦄ := by
  induction n generalizing l j with
  | zero =>
    rw [scheme.kept_level_loop]
    refine WP.spec_bind (U32.sub_spec hc) fun i hi ↦ ?_
    have hi : i.val = b.val - c.val := by omega
    refine WP.spec_bind (shift_one.spec i (by omega)) fun i1 hi1 ↦ ?_
    rw [hi] at hi1
    have hlt : ¬ j < i1 := by scalar_tac
    rw [ite_eq_right hlt, WP.spec_ok, hl, show j.val = 2 ^ (b.val - c.val) by omega]
  | succ n ih =>
    rw [scheme.kept_level_loop]
    refine WP.spec_bind (U32.sub_spec hc) fun i hi ↦ ?_
    have hi : i.val = b.val - c.val := by omega
    refine WP.spec_bind (shift_one.spec i (by omega)) fun i1 hi1 ↦ ?_
    rw [hi] at hi1
    have hlt : j < i1 := by scalar_tac
    rw [ite_eq_left hlt]
    have hle : (j.val + 1) * 2 ^ c.val ≤ 2 ^ 32 := by
      refine (Nat.mul_le_mul_right _ (show j.val + 1 ≤ 2 ^ (b.val - c.val) by omega)).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hlen : l.val.length = j.val := by rw [← level_length, hl, nodes_length]
    refine WP.spec_bind (subtree_root.spec p seed c j hc' hle) fun a ha ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec l a (by scalar_tac)) fun l1 hl1 ↦ ?_
    refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun j1 hj1 ↦ ?_
    have hj1 : j1.val = j.val + 1 := by simpa using hj1
    refine ih l1 j1 (by omega) ?_
    rw [level] at hl ⊢
    rw [hl1, List.map_append, hl, List.map_singleton, ha, hj1, nodes, nodes, List.range_succ,
      List.map_append, List.map_singleton, Nat.zero_add]

/-- The first loop keeps the levels from `z` to `b - 1`, and ends with node 0 of level `b`. -/
theorem loop0.spec (p : Array Std.U8 20#usize) (S : Bytes) (b : Std.U32) (hb : b.val ≤ 32) (n : ℕ)
    (l : alloc.vec.Vec (Array Std.U8 20#usize))
    (u : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 20#usize))) (z : Std.U32)
    (hz : z.val + n = b.val) (hu : u.val.length + n ≤ 32)
    (hl : level l = nodes (bytes p.val) S z.val 0 (2 ^ n)) :
    scheme.upper_levels_loop0 p b l u z ⦃ l' u' z' =>
      level l' = [node (bytes p.val) S b.val 0] ∧ z' = b ∧
      u'.val.length = u.val.length + n ∧
      u'.val.map level = u.val.map level ++
        (List.range n).map fun i ↦ nodes (bytes p.val) S (z.val + i) 0 (2 ^ (n - i)) ⦄ := by
  induction n generalizing l u z with
  | zero =>
    have hlt : ¬ z < b := by scalar_tac
    have hzb : z = b := by scalar_tac
    rw [scheme.upper_levels_loop0, ite_eq_right hlt, WP.spec_ok]
    simp [hl, hzb, nodes]
  | succ n ih =>
    have hlt : z < b := by scalar_tac
    rw [scheme.upper_levels_loop0, ite_eq_left hlt]
    refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun z1 hz1 ↦ ?_
    have hz1 : z1.val = z.val + 1 := by simpa using hz1
    have hle : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
    refine WP.spec_bind (above.spec p S z1 0#u32 z.val (2 ^ n) l hz1 (by
      rw [hl, pow_succ, Nat.mul_comm (2 ^ n)]; rfl) (by simpa using hle)) fun l1 hl1 ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec u l (by scalar_tac)) fun u1 hu1 ↦ ?_
    have hlen : u1.val.length = u.val.length + 1 := by simp [hu1]
    refine WP.spec_mono (ih l1 u1 z1 (by omega) (by omega) (by rw [hl1, hz1]; rfl)) ?_
    rintro ⟨l', u', z'⟩ ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, by omega, ?_⟩
    rw [h4, hu1, List.map_append, List.map_singleton, hl, hz1, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.append_assoc, List.singleton_append]
    congr 2
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.add_sub_add_right]
    congr 1
    omega

/-- The Rust surrogate is the specification's. -/
theorem surrogate.spec (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize) (z : Std.U32) :
    tree.surrogate p seed z
      ⦃ r => bytes r.val = run (Spec.surrogate (bytes p.val) (bytes seed.val) z.val) ⦄ := by
  rw [tree.surrogate]
  refine WP.spec_bind (address.spec _ _ _ _) fun a ha ↦ ?_
  refine WP.spec_mono (secrets.spec 20#usize p a seed) fun r hr ↦ ?_
  have hs : Spec.adrs hash.SURROGATE.val (0#u32).val z.val (1#u32).val =
      Spec.adrs Spec.SURROGATE 0 z.val 1 := by rw [hash.SURROGATE]; rfl
  rw [ha, hs, show (20#usize).val = 1 * Spec.N from rfl] at hr
  rw [Spec.surrogate, Spec.secrets, run_map, run_map, ← hr, Spec.chunks,
    Tree.toChunks_eq Spec.N (by decide) 1 _ (by simp [Spec.N])]
  simp [Spec.N, List.take_of_length_le]

/-- The second loop makes the spine from level `z` up. -/
theorem loop1.spec (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize) (n : ℕ)
    (l : alloc.vec.Vec (Array Std.U8 20#usize))
    (u : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 20#usize))) (z : Std.U32) (top : Bytes)
    (hz : z.val + n = 32) (hu : u.val.length + n ≤ 32) (hl : level l = [top]) :
    scheme.upper_levels_loop1 p seed l u z ⦃ l' u' =>
      u'.val.length ≤ 32 ∧
      u'.val.map level ++ [level l'] = u.val.map level ++
        run (Spec.spine (bytes p.val) (bytes seed.val) z.val top n) ⦄ := by
  induction n generalizing l u z top with
  | zero =>
    have hlt : ¬ z < tree.HEIGHT := by simp only [tree.HEIGHT]; scalar_tac
    rw [scheme.upper_levels_loop1, ite_eq_right hlt, WP.spec_ok]
    simp only [WP.uncurry'_pair, hl, Spec.spine, run_pure, and_true]
    omega
  | succ n ih =>
    have hlt : z < tree.HEIGHT := by simp only [tree.HEIGHT]; scalar_tac
    rw [scheme.upper_levels_loop1, ite_eq_left hlt]
    refine WP.spec_bind (surrogate.spec p seed z) fun s hs ↦ ?_
    refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun z1 hz1 ↦ ?_
    have hz1 : z1.val = z.val + 1 := by simpa using hz1
    refine WP.spec_bind (head.spec l top hl) fun a ha ↦ ?_
    refine WP.spec_bind (node.spec p z1 0#u32 a s) fun up hup ↦ ?_
    have hlen : l.val.length = 1 := by rw [← level_length, hl]; rfl
    refine WP.spec_bind (alloc.vec.Vec.push_spec l s (by scalar_tac)) fun l1 hl1 ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec u l1 (by scalar_tac)) fun u1 hu1 ↦ ?_
    refine WP.spec_bind (Pₘ := fun l2 ↦ level l2 = [bytes up.val]) ?_ fun l2 hl2 ↦ ?_
    · rw [scheme.single]
      refine WP.spec_mono (alloc.vec.Vec.push_spec _ up (by
        rw [alloc.vec.Vec.from_val]; scalar_tac)) fun r hr ↦ ?_
      rw [level, hr]
      simp
    have hlen1 : u1.val.length = u.val.length + 1 := by simp [hu1]
    refine WP.spec_mono (ih l2 u1 z1 _ (by omega) (by omega) hl2) ?_
    rintro ⟨l', u'⟩ ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hl1 : level l1 = [top, bytes s.val] := by
      rw [level] at hl ⊢
      rw [hl1, List.map_append, hl]
      rfl
    rw [h2, hu1, List.map_append, List.map_singleton, hl1, hup, ha, hs, hz1]
    simp only [Spec.spine, run_bind, run_pure, List.append_assoc, List.singleton_append]
    rfl

/-- `cached` is the smaller of 10 and `b`. -/
theorem cached.spec (b : Std.U32) : scheme.cached b ⦃ c => c.val = min 10 b.val ⦄ := by
  rw [scheme.cached, scheme.CACHED]
  split
  · rw [WP.spec_ok]; scalar_tac
  · rw [WP.spec_ok]; scalar_tac

/-- The level that the key keeps lowest. -/
theorem kept_level.spec (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize) (b : Std.U32)
    (hb : b.val ≤ 32) :
    scheme.kept_level p seed b ⦃ l =>
      level l = nodes (bytes p.val) (bytes seed.val) (min 10 b.val) 0
        (2 ^ (b.val - min 10 b.val)) ⦄ := by
  rw [scheme.kept_level]
  refine WP.spec_bind (cached.spec b) fun c hc ↦ ?_
  rw [← hc]
  exact kept_level_loop.spec p seed b c hb (by omega) (by omega) (by omega) _ _ 0#u32
    (Nat.zero_add _) (by simp [level, nodes])

/-- The Rust key generation keeps the specification's levels from `min 10 b` up. -/
theorem upper_levels.spec (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize) (b : Std.U32)
    (hb : b.val ≤ 32) (l : alloc.vec.Vec (Array Std.U8 20#usize))
    (hl : level l = nodes (bytes p.val) (bytes seed.val) (min 10 b.val) 0
      (2 ^ (b.val - min 10 b.val))) :
    scheme.upper_levels p seed b l ⦃ u =>
      u.val.map level = upper (bytes p.val) (bytes seed.val) b.val (min 10 b.val) ⦄ := by
  have hm : 32 < Usize.max := by scalar_tac
  rw [scheme.upper_levels]
  refine WP.spec_bind (cached.spec b) fun c hc ↦ ?_
  rw [← hc] at hl ⊢
  refine WP.spec_bind (loop0.spec p (bytes seed.val) b hb (b.val - c.val) l _ c (by omega)
    (by simp; omega) hl) ?_
  rintro ⟨l1, u, z⟩ ⟨hl1, rfl, hu, hu1⟩
  have hu : u.val.length = z.val - c.val := by simpa using hu
  refine WP.spec_bind (loop1.spec p seed (32 - z.val) l1 u z _ (by omega) (by omega) hl1) ?_
  rintro ⟨l2, u1⟩ ⟨h1, h2⟩
  refine WP.spec_mono (alloc.vec.Vec.push_spec u1 l2 (by omega)) fun r hr ↦ ?_
  rw [hr, List.map_append, List.map_singleton, h2, hu1, upper]
  simp

end libxmss.Proofs.Keygen
