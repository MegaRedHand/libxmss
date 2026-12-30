import Libxmss.Proofs.Signer.Restart

/-! # A key made before, from nodes that may be wrong

`Keygen::new` checks the first node only. Whatever the others are, `finish` returns, with a signer whose
public key it gives too, and `finish_registered` gives a signer of the registered key or none. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

open Keygen (cached.spec level_length loop1.spec)

/-- The first loop, on any `2^n` nodes: one node is left, and the levels kept have the widths of a key. -/
theorem loop0.any (p : Array Std.U8 20#usize) (b : Std.U32) (hb : b.val ≤ 32) (n : ℕ)
    (l : Hashes) (u : alloc.vec.Vec Hashes) (z : Std.U32) (hz : z.val + n = b.val)
    (hu : u.val.length + n ≤ 32) (hl : l.val.length = 2 ^ n) :
    scheme.upper_levels_loop0 p b l u z ⦃ l' u' z' => l'.val.length = 1 ∧ z' = b ∧
      u'.val.map (·.val.length) =
        u.val.map (·.val.length) ++ (List.range n).map fun i ↦ 2 ^ (n - i) ⦄ := by
  induction n generalizing l u z with
  | zero =>
    rw [scheme.upper_levels_loop0, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨hl, by scalar_tac, by simp⟩
  | succ n ih =>
    rw [scheme.upper_levels_loop0, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun z1 hz1 ↦ ?_
    have hz1 : z1.val = z.val + 1 := by simpa using hz1
    have hle : 2 ^ n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
    have hd : (alloc.vec.Vec.deref l).val.length = 2 ^ (n + 1) := by
      rw [← hl]; simp [alloc.vec.Vec.deref]
    have hh : 2 ^ (n + 1) / 2 = 2 ^ n := by rw [pow_succ]; omega
    refine WP.spec_bind (level_above.spec p z1 0#u32 (alloc.vec.Vec.deref l) (by
      rw [Slice.length, hd, hh]; simpa using hle)) fun l1 hl1 ↦ ?_
    have hl1 : l1.val.length = 2 ^ n := by
      rw [← level_length, hl1, run_mapM, List.length_map, List.length_range, List.length_map, hd, hh]
    refine WP.spec_bind (alloc.vec.Vec.push_spec u l (by scalar_tac)) fun u1 hu1 ↦ ?_
    refine WP.spec_mono (ih l1 u1 z1 (by omega) (by simp [hu1]; omega) hl1) ?_
    rintro ⟨l', u', z'⟩ ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [h3, hu1, List.map_append, List.map_singleton, hl, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.append_assoc, List.singleton_append]
    congr 2
    refine List.map_congr_left fun i _ ↦ ?_
    simp

private theorem getD_length {α : Type} (x : List (List α)) (j : ℕ) :
    (x.map List.length).getD j 0 = (x.getD j []).length := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x[j]? <;> rfl

/-- The levels of a key from any nodes have the widths of a key's. -/
theorem upper_levels.any (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize) (b : Std.U32)
    (hb : b.val ≤ 32) (l : Hashes) (hl : l.val.length = 2 ^ (b.val - min 10 b.val)) :
    scheme.upper_levels p seed b l ⦃ u => u.val.length = 33 - min 10 b.val ∧
      ∀ i (h : i < u.val.length), (u.val[i]).val.length =
        if min 10 b.val + i < b.val then 2 ^ (b.val - (min 10 b.val + i))
        else if min 10 b.val + i < 32 then 2 else 1 ⦄ := by
  have hm : 32 < Usize.max := by scalar_tac
  rw [scheme.upper_levels]
  refine WP.spec_bind (cached.spec b) fun c hc ↦ ?_
  rw [← hc] at hl ⊢
  refine WP.spec_bind (loop0.any p b hb (b.val - c.val) l _ c (by omega) (by simp; omega) hl) ?_
  rintro ⟨l1, u, z⟩ ⟨hl1, rfl, hu⟩
  have hun : u.val.length = z.val - c.val := by simpa using congrArg List.length hu
  obtain ⟨top, ht⟩ := List.length_eq_one_iff.1 ((level_length l1).trans hl1)
  refine WP.spec_bind (loop1.spec p seed (32 - z.val) l1 u z top (by omega) (by omega) ht) ?_
  rintro ⟨l2, u1⟩ ⟨h1, h2⟩
  refine WP.spec_mono (alloc.vec.Vec.push_spec u1 l2 (by omega)) fun r hr ↦ ?_
  have hw : r.val.map (·.val.length) = ((List.range (z.val - c.val)).map fun i ↦
      2 ^ (z.val - c.val - i)) ++ (run (Spec.spine (bytes p.val) (bytes seed.val) z.val top
        (32 - z.val))).map List.length := by
    have := congrArg (List.map List.length) h2
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def,
      level_length] at this
    rw [hr, List.map_append, List.map_singleton, this, hu]
    simp
  have hn : r.val.length = 33 - c.val := by
    have := congrArg List.length hw
    simp only [List.length_map, List.length_append, List.length_range,
      Keygen.spine_length] at this
    omega
  refine ⟨hn, fun i hi ↦ ?_⟩
  have e : (r.val[i]).val.length = (r.val.map (·.val.length)).getD i 0 := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [e, hw]
  by_cases h : c.val + i < z.val
  · rw [ite_eq_left h, List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp [Nat.sub_sub]
  · have hs := Keygen.spine_width (bytes p.val) (bytes seed.val) (32 - z.val) z.val
      (i - (z.val - c.val)) top (by omega)
    rw [ite_eq_right h, List.getD_append_right _ _ _ _ (by simp; omega), List.length_map,
      List.length_range]
    refine (getD_length (run (Spec.spine _ _ _ _ _)) _).trans (hs.trans ?_)
    split_ifs <;> first | rfl | omega

/-- `assemble` makes a key from any nodes, as many as the key keeps. Its public key is the one that the
secret key signs under. -/
theorem assemble.any (seed : Array Std.U8 32#usize) (b : Std.U32) (hb : b.val ≤ 32)
    (p : Array Std.U8 20#usize) (prf : Array Std.U8 32#usize) (l : Hashes)
    (hl : l.val.length = 2 ^ (b.val - min 10 b.val)) :
    scheme.assemble seed b p prf l ⦃ pk sk => Valid sk ∧ sk.seed = seed ∧ sk.b = b ∧
      sk.p = p ∧ sk.prf = prf ∧ bytes pk.val = bytes sk.p.val ++ bytes sk.root.val ⦄ := by
  have hN : hash.N.val = 20 := by simp [hash.N]
  rw [scheme.assemble, tree.HEIGHT]
  refine WP.spec_bind (upper_levels.any p seed b hb l hl) fun u ⟨hlen, hw⟩ ↦ ?_
  refine WP.spec_bind (cached.spec b) fun c hc ↦ ?_
  refine WP.spec_bind (U32.sub_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
  have hi1 : i1.val = 32 - min 10 b.val := by rw [← hc]; exact hi1.1
  simp only [lift, bind_ok]
  have hi2 : (UScalar.cast .Usize i1).val = 32 - min 10 b.val := by
    rw [U32.cast_Usize_val_eq, hi1]
  have hlt : (UScalar.cast .Usize i1).val < u.val.length := by rw [hi2, hlen]; omega
  simp only [alloc.vec.Vec.index_slice_index]
  refine WP.spec_bind (alloc.vec.Vec.index_usize_spec u _ hlt) fun v hv ↦ ?_
  have hv0 : 0 < v.val.length := by
    rw [hv]
    have := hw _ hlt
    rw [this]
    split_ifs <;> simp
  refine WP.spec_bind (alloc.vec.Vec.index_usize_spec v 0#usize hv0) fun root _ ↦ ?_
  refine WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice _ _ (by scalar_tac)) ?_
  rintro ⟨s, back⟩ ⟨-, hs, hback⟩
  refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by
    rw [hs, hN]; simp [Array.to_slice])) fun s2 hs2 ↦ ?_
  refine WP.spec_bind (Array.index_mut_SliceIndexRangeFromUsizeSlice _ _ (by scalar_tac)) ?_
  rintro ⟨s3, back1⟩ ⟨-, hs3, hback1⟩
  refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by
    rw [hs3, hN]; simp [Array.to_slice])) fun s5 hs5 ↦ ?_
  rw [WP.spec_ok]
  refine ⟨⟨hb, hlen, hw⟩, rfl, rfl, rfl, rfl, ?_⟩
  have hpub : (back1 s5).val = p.val ++ root.val := by
    rw [hback1, hback, hN, hs2, hs5]
    simp only [Array.to_slice, Slice.from_val]
    exact Keygen.setSlice_halves _ _ _ (by simp) (by simp) (by simp)
  simp only [hpub, bytes_append]

/-- What `Keygen::new` makes sure of. The nodes may be wrong. -/
structure KeygenOk (g : signer.Keygen) : Prop where
  b_le : g.b.val ≤ 32
  count : g.nodes.val.length ≤ 2 ^ (g.b.val - min 10 g.b.val)

theorem Keygen.new.ok (seed : Array Std.U8 32#usize) (b : Std.U32) (l : Hashes) :
    signer.Keygen.new seed b l ⦃ o => ∀ g, o = some g → KeygenOk g ⦄ := by
  refine WP.spec_mono (Keygen.new.spec seed b l) fun o ⟨h1, h2⟩ g hg ↦ ?_
  obtain ⟨-, h4, h5, -⟩ := h2 g hg
  have h : b.val ≤ 32 ∧ l.val.length ≤ 2 ^ (b.val - min 10 b.val) ∧ FirstRight seed b l := by
    by_contra h
    rw [h1.2 h] at hg
    cases hg
  exact ⟨h4 ▸ h.1, by rw [h4, h5]; exact h.2.1⟩

private theorem Keygen.left.any (g : signer.Keygen) (hg : KeygenOk g) :
    signer.Keygen.left g
      ⦃ n => n.val = 2 ^ (g.b.val - min 10 g.b.val) - g.nodes.val.length ⦄ := by
  have hb := hg.b_le
  have hcount := hg.count
  rw [signer.Keygen.left]
  refine WP.spec_bind (cached.spec g.b) fun c hc ↦ ?_
  refine WP.spec_bind (U32.sub_spec (by omega)) fun d hd ↦ ?_
  have hd : d.val = g.b.val - min 10 g.b.val := by omega
  refine WP.spec_bind (shift_one_usize.spec d (by omega)) fun n hn ↦ ?_
  rw [← hd, ← hn] at hcount ⊢
  refine WP.spec_mono (Usize.sub_spec (by simpa using hcount)) fun r hr ↦ ?_
  simpa using hr.1

/-- One thread appends as many nodes as it is asked for, whatever the ones before are. -/
private theorem advance_loop0.any (seed : Array Std.U8 32#usize) (p : Array Std.U8 20#usize)
    (k : dispatch.Engine) (height «to» : Std.U32) (hh : height.val ≤ 10)
    (h : «to».val * 2 ^ height.val ≤ 2 ^ 32)
    (h8 : ∀ j < «to».val, j * 2 ^ height.val + 8 ≤ 2 ^ 32) (n : ℕ)
    (v : alloc.vec.Vec (Array Std.U8 20#usize)) (j : Std.U32) (hn : j.val + n = «to».val)
    (hv : v.val.length = j.val) :
    signer.Keygen.advance_loop0 seed p v «to» k height j ⦃ r => r.val.length = «to».val ⦄ := by
  induction n generalizing v j with
  | zero =>
    rw [signer.Keygen.advance_loop0, ite_eq_right (by scalar_tac), WP.spec_ok]
    omega
  | succ n ih =>
    rw [signer.Keygen.advance_loop0, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (root.spec k p seed height j hh (h8 _ (by omega))
      ((Nat.mul_le_mul_right _ (by omega)).trans h)) fun a _ ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec v a (by scalar_tac)) fun v1 hv1 ↦ ?_
    refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun j1 hj1 ↦ ?_
    have hj1 : j1.val = j.val + 1 := by simpa using hj1
    exact ih v1 j1 (by omega) (by rw [hv1]; simp; omega)

/-- `advance` returns whatever the nodes are, with `count` more of them, or all that were left. -/
theorem Keygen.advance.any (g : signer.Keygen) (hg : KeygenOk g) (count threads : Std.Usize)
    (hp : threads.val ≤ 1 ∨ ParallelRoots) :
    signer.Keygen.advance g count threads ⦃ g' => KeygenOk g' ∧ g'.seed = g.seed ∧ g'.b = g.b ∧
      g'.nodes.val.length =
        min (g.nodes.val.length + count.val) (2 ^ (g.b.val - min 10 g.b.val)) ⦄ := by
  have hb := hg.b_le
  have hcount := hg.count
  have hN : 2 ^ (g.b.val - min 10 g.b.val) ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) (by omega)
  have hm : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hfit : 2 ^ (g.b.val - min 10 g.b.val) * 2 ^ min 10 g.b.val ≤ 2 ^ 32 := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h8 : ∀ j < 2 ^ (g.b.val - min 10 g.b.val), j * 2 ^ min 10 g.b.val + 8 ≤ 2 ^ 32 :=
    fun j hj ↦ (node_bounds hb hj).1
  generalize hNe : 2 ^ (g.b.val - min 10 g.b.val) = N at *
  rw [signer.Keygen.advance]
  simp only [lift, bind_ok, dispatch.Engine.detect]
  have hfrom : (UScalar.cast .U32 (alloc.vec.Vec.len g.nodes)).val = g.nodes.val.length := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by simp; omega)]; simp
  generalize UScalar.cast .U32 (alloc.vec.Vec.len g.nodes) = from' at hfrom ⊢
  refine WP.spec_bind (Keygen.left.any g hg) fun left hleft ↦ ?_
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
  have hto1 : to'.val * 2 ^ height.val ≤ 2 ^ 32 := by
    rw [hh]; exact (Nat.mul_le_mul_right _ (by omega)).trans hfit
  have hto8 : ∀ j < to'.val, j * 2 ^ height.val + 8 ≤ 2 ^ 32 := by
    rw [hh]; exact fun j hj ↦ h8 j (by omega)
  have done : ∀ v : alloc.vec.Vec (Array Std.U8 20#usize), v.val.length = to'.val →
      KeygenOk { g with nodes := v } ∧ v.val.length = min (g.nodes.val.length + count.val) N :=
    fun v hl ↦ ⟨⟨hb, by simp only [hNe]; omega⟩, hl.trans hto⟩
  by_cases ht : threads ≤ 1#usize
  · rw [ite_eq_left ht]
    refine WP.spec_bind (advance_loop0.any g.seed g.p _ height to' (by omega) hto1 hto8
      (to'.val - from'.val) g.nodes from' (by omega) hfrom.symm) fun v hv ↦ ?_
    rw [WP.spec_ok]
    exact ⟨(done v hv).1, rfl, rfl, (done v hv).2⟩
  · rw [ite_eq_right ht]
    have hp : ParallelRoots := hp.resolve_left (by scalar_tac)
    refine WP.spec_bind (hp threads g.p g.seed height from' to' (by scalar_tac)
      (by omega) (by omega) (by omega) hto1 hto8) fun l hl ↦ ?_
    have hll : l.val.length = to'.val - from'.val := by
      rw [← level_length, hl, Keygen.nodes_length]
    refine WP.spec_bind (advance_loop1.spec l g.nodes l.val.length 0#usize (by simp) (by omega))
      fun v hv' ↦ ?_
    rw [WP.spec_ok]
    have hv : v.val.length = to'.val := by rw [hv']; simp; omega
    exact ⟨(done v hv).1, rfl, rfl, (done v hv).2⟩

private theorem Keygen.signer.any (g : signer.Keygen) (hg : KeygenOk g) (next : Std.U64) :
    signer.Keygen.signer g next ⦃ x =>
      if g.nodes.val.length = 2 ^ (g.b.val - min 10 g.b.val) then
        ∃ pk s, x.1 = some (pk, s) ∧ SignerHolds s ∧ s.next = next ∧ s.key.seed = g.seed ∧
          s.key.b = g.b ∧ bytes pk.val = bytes s.key.p.val ++ bytes s.key.root.val
      else x.1 = none ⦄ := by
  have hb := hg.b_le
  have hcount := hg.count
  rw [signer.Keygen.signer]
  refine WP.spec_bind (Keygen.left.any g hg) fun left hleft ↦ ?_
  by_cases hn : g.nodes.val.length = 2 ^ (g.b.val - min 10 g.b.val)
  swap
  · rw [ite_eq_left (show left > 0#usize by scalar_tac), WP.spec_ok, ite_eq_right hn]
  simp only [ite_eq_right (show ¬ left > 0#usize by scalar_tac), ite_eq_left hn]
  refine WP.spec_bind (assemble.any g.seed g.b hb g.p g.prf g.nodes hn) ?_
  rintro ⟨pk, key⟩ ⟨hk, h1, h2, -, -, h3⟩
  refine WP.spec_bind (Signer.new.spec key hk next) fun s ⟨hs, hsk, hsn⟩ ↦ ?_
  refine (WP.spec_ok _).2 ⟨pk, s, rfl, hs, hsn, ?_, ?_, ?_⟩ <;> rw [hsk]
  exacts [h1, h2, h3]

/-- `finish` returns whatever the nodes are: `none` exactly if there are nodes left to make, and otherwise
a signer and the public key that it signs under. -/
theorem Keygen.finish.any (g : signer.Keygen) (hg : KeygenOk g) (next : Std.U64) :
    signer.Keygen.finish g next ⦃ o =>
      if g.nodes.val.length = 2 ^ (g.b.val - min 10 g.b.val) then
        ∃ pk s, o = some (pk, s) ∧ SignerHolds s ∧ s.next = next ∧ s.key.seed = g.seed ∧
          s.key.b = g.b ∧ bytes pk.val = bytes s.key.p.val ++ bytes s.key.root.val
      else o = none ⦄ :=
  WP.spec_bind (Keygen.signer.any g hg next) fun _ h ↦ (WP.spec_ok _).2 h

/-- `finish_registered` is `finish` for a key generation that makes the registered public key, and gives
no signer for any other. -/
theorem Keygen.finish_registered.eq (g : signer.Keygen) (hg : KeygenOk g)
    («public» : Array Std.U8 40#usize) (next : Std.U64) :
    signer.Keygen.finish_registered g «public» next ⦃ o => ∀ s, o = some s ↔
      signer.Keygen.finish g next = ok (some («public», s)) ⦄ := by
  obtain ⟨⟨o, g'⟩, h, -⟩ := exists_ok (Keygen.signer.any g hg next)
  have hf : signer.Keygen.finish g next = ok o := by
    rw [signer.Keygen.finish, h, bind_ok]
    rfl
  rw [hf, signer.Keygen.finish_registered]
  cases o with
  | none =>
    have hr : signer.Keygen.registered g «public» next = ok (none, g') := by
      rw [signer.Keygen.registered, h, bind_ok]
      rfl
    rw [hr, bind_ok]
    exact (WP.spec_ok _).2 (by simp)
  | some x =>
    obtain ⟨pk, s⟩ := x
    obtain ⟨r, he, hb⟩ := exists_ok (SignVerify.array_eq.spec pk «public»)
    have hr : signer.Keygen.registered g «public» next =
        if r then ok (some s, g') else ok (none, g') := by
      rw [signer.Keygen.registered, h, bind_ok]
      change Std.bind (core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 pk «public») (fun b ↦
        if b then ok (some s, g') else ok (none, g')) = _
      rw [he, bind_ok]
    rw [hr]
    by_cases h : pk = «public»
    · subst h
      rw [ite_eq_left (by simp_all), bind_ok]
      exact (WP.spec_ok _).2 (by simp)
    · have : r = false := by
        rw [hb]
        exact beq_eq_false_iff_ne.2 fun e ↦ h ((Array.eq_iff _ _).2 (bytes_injective e))
      rw [ite_eq_right (by simp [this]), bind_ok]
      exact (WP.spec_ok _).2 (by simp [h])

/-- Whatever nodes were given, `finish_registered` returns, and a signer that it gives signs under the
registered public key, from the leaf index `next` on. -/
theorem Keygen.finish_registered.any (g : signer.Keygen) (hg : KeygenOk g)
    («public» : Array Std.U8 40#usize) (next : Std.U64) :
    signer.Keygen.finish_registered g «public» next ⦃ o => ∀ s, o = some s →
      SignerHolds s ∧ s.next = next ∧ s.key.seed = g.seed ∧ s.key.b = g.b ∧
        bytes «public».val = bytes s.key.p.val ++ bytes s.key.root.val ⦄ := by
  refine WP.spec_mono (Keygen.finish_registered.eq g hg «public» next) fun o ho s hs ↦ ?_
  have h := Keygen.finish.any g hg next
  rw [(ho s).1 hs, WP.spec_ok] at h
  split_ifs at h
  obtain ⟨_, _, heq, h⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj heq)
  exact h

/-- With all the nodes of the key, right ones, and its public key, it gives the specification's key. -/
theorem Keygen.finish_registered.spec (seed : Array Std.U8 32#usize) (b : Std.U32) (g : signer.Keygen)
    (hg : KeygenHolds g seed b) («public» : Array Std.U8 40#usize) (next : Std.U64) :
    signer.Keygen.finish_registered g «public» next ⦃ o => ∃ h : b.val < Spec.H + 1,
      let key := run (Spec.keygen (bytes seed.val) ⟨b.val, h⟩)
      if g.nodes.val.length = 2 ^ (b.val - min 10 b.val) ∧ bytes «public».val = key.1 then
        ∃ s, o = some s ∧ SignerHolds s ∧ s.next = next ∧ secretKey s.key = key.2
      else o = none ⦄ := by
  have hok : KeygenOk g := ⟨hg.b_eq ▸ hg.b_le, by rw [hg.b_eq]; exact hg.count⟩
  refine WP.spec_mono (Keygen.finish_registered.eq g hok «public» next) fun o ho ↦ ?_
  have hb := hg.b_le
  refine ⟨by simp [Spec.H]; omega, ?_⟩
  intro key
  obtain ⟨o', ho', h⟩ := exists_ok (Keygen.finish.spec seed b g hg next)
  have none_of (h : ∀ s, o ≠ some s) : o = none := by
    cases o with
    | none => rfl
    | some s => exact absurd rfl (h s)
  by_cases hn : g.nodes.val.length = 2 ^ (b.val - min 10 b.val)
  swap
  · rw [ite_eq_right hn] at h
    rw [ite_eq_right fun h ↦ hn h.1]
    refine none_of fun s hs ↦ ?_
    have := (ho s).1 hs
    rw [ho', h] at this
    simp at this
  rw [ite_eq_left hn] at h
  obtain ⟨pk, s, rfl, -⟩ := h
  obtain ⟨hs, hnext, _, hrun⟩ := Keygen.finish.holds seed b g hg next pk s ho'
  obtain ⟨hpk, hsk⟩ := Prod.mk.inj hrun
  by_cases hp : bytes «public».val = key.1
  · rw [ite_eq_left ⟨hn, hp⟩]
    have : «public» = pk := (Array.eq_iff _ _).2 (bytes_injective (hp.trans hpk.symm))
    exact ⟨s, (ho s).2 (this ▸ ho'), hs, hnext, hsk⟩
  · rw [ite_eq_right fun h ↦ hp h.2]
    refine none_of fun t ht ↦ hp ?_
    have := (ho t).1 ht
    rw [ho'] at this
    obtain ⟨rfl, -⟩ : pk = «public» ∧ s = t := by simpa using this
    exact hpk

end libxmss.Proofs
