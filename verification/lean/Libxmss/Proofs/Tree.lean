import Libxmss.Proofs.Wots
import Libxmss.Proofs.Tree.Chunks

/-! # The Merkle tree is the specification's -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

/-- A level of the Rust tree as the specification's. -/
def level (l : alloc.vec.Vec (Array Std.U8 20#usize)) : List Bytes := l.val.map fun x ↦ bytes x.val

/-- A `foldlM` runs step by step. -/
theorem Tree.run_foldlM {α β : Type} (f : β → α → Perm β) (l : List α) (x : β) :
    run (l.foldlM f x) = l.foldl (fun x a ↦ run (f x a)) x := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp [ih]

theorem Tree.zipIdx_map_range {α : Type} (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).zipIdx = (List.range n).map fun i ↦ (f i, i) := by
  apply List.ext_getElem <;> simp

/-- A Rust node is the specification's. -/
theorem node.spec (p : Array Std.U8 20#usize) (z j : Std.U32) (x y : Array Std.U8 20#usize) :
    tree.node p z j x y ⦃ r =>
      bytes r.val = run (Spec.treeNode (bytes p.val) z.val j.val (bytes x.val ++ bytes y.val)) ⦄ := by
  rw [tree.node]
  refine WP.spec_bind (address.spec _ _ _ _) fun a ha ↦ ?_
  refine WP.spec_mono (th2.spec p a x y) fun r hr ↦ ?_
  rw [hr, ha, Spec.treeNode, hash.TREE]
  rfl

/-- One step of the climb from the leaf at index `e`, from level `z` to level `z + 1`. -/
def climbStep (P : Bytes) (path : Bytes) (e : ℕ) (value : Bytes) (z : ℕ) : Bytes :=
  let sibling := (path.drop (z * 20)).take 20
  run (Spec.treeNode P (z + 1) (e / 2 ^ (z + 1))
    (if e / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value))

/-- The loop from level `z` on climbs the levels from `z` on. -/
theorem climb_loop.spec (p : Array Std.U8 20#usize) (path : Array Std.U8 640#usize) (e n : ℕ)
    (value : Array Std.U8 20#usize) (index z : Std.U32) (hz : z.val + n = 32)
    (hi : index.val = e / 2 ^ z.val) :
    tree.climb_loop p path value index z ⦃ r =>
      bytes r.val = (List.range' z.val n).foldl (climbStep (bytes p.val) (bytes path.val) e)
        (bytes value.val) ⦄ := by
  induction n generalizing value index z with
  | zero =>
    have h : ¬ z < tree.HEIGHT := by simp only [tree.HEIGHT]; scalar_tac
    rw [tree.climb_loop, ite_eq_right h, WP.spec_ok]
    rfl
  | succ n ih =>
    have h : z < tree.HEIGHT := by simp only [tree.HEIGHT]; scalar_tac
    have hN : hash.N.val = 20 := by simp [hash.N]
    rw [tree.climb_loop, ite_eq_left h]
    simp only [lift, bind_ok]
    have hc : (UScalar.cast .Usize z).val = z.val := U32.cast_Usize_val_eq z
    refine WP.spec_bind (Usize.mul_spec (by rw [hc, hN]; scalar_tac)) fun i hi1 ↦ ?_
    rw [hc, hN] at hi1
    refine WP.spec_bind (hash_at.spec _ i (by simp [Array.to_slice]; omega)) fun s hs ↦ ?_
    refine WP.spec_bind (U32.div_spec index (by simp)) fun parent hp ↦ ?_
    have hp : parent.val = e / 2 ^ (z.val + 1) := by
      rw [hp, hi, Nat.div_div_eq_div_mul, pow_succ]; rfl
    have hand : (index &&& 1#u32 = 0#u32) ↔ e / 2 ^ z.val % 2 = 0 := by
      rw [← hi, UScalar.eq_equiv, UScalar.val_and]
      simp [Nat.and_one_is_mod]
    have hs : bytes s.val = ((bytes path.val).drop (z.val * 20)).take 20 := by
      rw [hs, hi1]; simp [bytes, Array.to_slice, List.map_take, List.map_drop]
    refine WP.spec_bind (Pₘ := fun v : Array Std.U8 20#usize ↦
      bytes v.val = climbStep (bytes p.val) (bytes path.val) e (bytes value.val) z.val) ?_ fun v hv ↦ ?_
    · have key : ∀ x y : Array Std.U8 20#usize, (do
          let i3 ← z + 1#u32
          tree.node p i3 parent x y) ⦃ r => bytes r.val =
            run (Spec.treeNode (bytes p.val) (z.val + 1) (e / 2 ^ (z.val + 1))
              (bytes x.val ++ bytes y.val)) ⦄ := by
        intro x y
        refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun w hw ↦ ?_
        refine WP.spec_mono (node.spec p w parent x y) fun r hr ↦ ?_
        rw [hr, hw, hp]; rfl
      by_cases hb : e / 2 ^ z.val % 2 = 0
      · rw [ite_eq_left (hand.2 hb)]
        refine WP.spec_mono (key _ _) fun r hr ↦ ?_
        simp only [climbStep, hr, ite_eq_left hb, hs]
      · rw [ite_eq_right (mt hand.1 hb)]
        refine WP.spec_mono (key _ _) fun r hr ↦ ?_
        simp only [climbStep, hr, ite_eq_right hb, hs]
    · refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun w hw ↦ ?_
      have hw : w.val = z.val + 1 := by simpa using hw
      refine WP.spec_mono (ih v parent w (by omega) (by rw [hp, hw])) fun r hr ↦ ?_
      rw [hr, hv, hw, List.range'_succ, List.foldl_cons]

theorem climb.spec (p leaf : Array Std.U8 20#usize) (e : Std.U32) (path : Array Std.U8 640#usize) :
    tree.climb p leaf e path ⦃ r =>
      bytes r.val = run (Spec.climb (Spec.treeNode (bytes p.val)) (bytes leaf.val) e.val
        (Spec.chunks (bytes path.val) 20)) ⦄ := by
  refine WP.spec_mono (climb_loop.spec p path e.val 32 leaf e 0#u32 (by simp) (by simp)) fun r hr ↦ ?_
  rw [hr, Spec.climb, Tree.run_foldlM, Spec.chunks, Tree.toChunks_eq 20 (by decide) 32 _ (by simp),
    Tree.zipIdx_map_range, List.foldl_map, List.range_eq_range']
  rfl

/-- The loop from leaf `j` on appends the leaves from `j` on. -/
theorem leaves_loop.spec (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize)
    (first count : Std.U32) (h : first.val + count.val ≤ 2 ^ 32) (n : ℕ)
    (out : alloc.vec.Vec (Array Std.U8 20#usize)) (j : Std.U32) (hj : j.val + n = count.val)
    (ho : level out = (List.range j.val).map fun j ↦
      run (Spec.wotsPk (bytes p.val) (bytes seed.val) (first.val + j))) :
    tree.leaves_loop p seed first count out j ⦃ r =>
      level r = (List.range count.val).map fun j ↦
        run (Spec.wotsPk (bytes p.val) (bytes seed.val) (first.val + j)) ⦄ := by
  induction n generalizing out j with
  | zero =>
    have hlt : ¬ j < count := by scalar_tac
    rw [tree.leaves_loop, ite_eq_right hlt, WP.spec_ok, ho, show j.val = count.val by omega]
  | succ n ih =>
    have hlt : j < count := by scalar_tac
    have hl : out.val.length = j.val := by simpa [level] using congrArg List.length ho
    rw [tree.leaves_loop, ite_eq_left hlt]
    refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun i hi ↦ ?_
    refine WP.spec_bind (leaf.spec p seed i) fun a ha ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec out a (by scalar_tac)) fun out1 ho1 ↦ ?_
    refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun j1 hj1 ↦ ?_
    have hj1 : j1.val = j.val + 1 := by simpa using hj1
    refine ih out1 j1 (by omega) ?_
    rw [level] at ho ⊢
    rw [ho1, List.map_append, ho, hj1, List.range_succ, List.map_append, List.map_singleton,
      List.map_singleton, ha, hi]

theorem leaves.spec (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize)
    (first count : Std.U32) (h : first.val + count.val ≤ 2 ^ 32) :
    tree.leaves p seed first count ⦃ r =>
      level r = run ((List.range count.val).mapM fun j ↦
        Spec.wotsPk (bytes p.val) (bytes seed.val) (first.val + j)) ⦄ := by
  refine WP.spec_mono (leaves_loop.spec p seed first count h count.val _ 0#u32 (by simp)
    (by simp [level])) fun r hr ↦ ?_
  rw [hr, run_mapM]

/-- The loop from node `j` on appends the nodes from `j` on. -/
theorem level_above_loop.spec (p : Array Std.U8 20#usize) (z first : Std.U32)
    (low : Slice (Array Std.U8 20#usize)) (half : Std.Usize) (hh : half.val = low.val.length / 2)
    (h : first.val + half.val ≤ 2 ^ 32) (n : ℕ)
    (out : alloc.vec.Vec (Array Std.U8 20#usize)) (j : Std.Usize) (hj : j.val + n = half.val)
    (ho : level out = (List.range j.val).map fun j ↦
      run (Spec.treeNode (bytes p.val) z.val (first.val + j)
        ((low.val.map fun x ↦ bytes x.val).getD (2 * j) [] ++
          (low.val.map fun x ↦ bytes x.val).getD (2 * j + 1) []))) :
    tree.level_above_loop p z first low out half j ⦃ r =>
      level r = (List.range half.val).map fun j ↦
        run (Spec.treeNode (bytes p.val) z.val (first.val + j)
          ((low.val.map fun x ↦ bytes x.val).getD (2 * j) [] ++
            (low.val.map fun x ↦ bytes x.val).getD (2 * j + 1) [])) ⦄ := by
  induction n generalizing out j with
  | zero =>
    have hlt : ¬ j < half := by scalar_tac
    rw [tree.level_above_loop, ite_eq_right hlt, WP.spec_ok, ho, show j.val = half.val by omega]
  | succ n ih =>
    have hlt : j < half := by scalar_tac
    have hl : out.val.length = j.val := by simpa [level] using congrArg List.length ho
    have hm : low.val.length ≤ Usize.max := low.property
    have hc : (UScalar.cast .U32 j).val = j.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U32 j (by simp; omega)
    rw [tree.level_above_loop, ite_eq_left hlt]
    simp only [lift, bind_ok]
    refine WP.spec_bind (U32.add_spec (by rw [hc]; scalar_tac)) fun i hi ↦ ?_
    refine WP.spec_bind (Usize.mul_spec (by simp; omega)) fun i2 hi2 ↦ ?_
    have hi2 : i2.val = 2 * j.val := by simpa using hi2
    have b2 : i2.val < low.val.length := by omega
    refine WP.spec_bind (Slice.index_usize_spec low i2 b2) fun a ha ↦ ?_
    refine WP.spec_bind (Usize.add_spec (by simp; omega)) fun i3 hi3 ↦ ?_
    have hi3 : i3.val = 2 * j.val + 1 := by rw [← hi2]; simpa using hi3
    have b3 : i3.val < low.val.length := by omega
    refine WP.spec_bind (Slice.index_usize_spec low i3 b3) fun b hb ↦ ?_
    refine WP.spec_bind (node.spec p z i a b) fun v hv ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec out v (by omega)) fun out1 ho1 ↦ ?_
    refine WP.spec_bind (Usize.add_spec (by simp; omega)) fun j1 hj1 ↦ ?_
    have hj1 : j1.val = j.val + 1 := by simpa using hj1
    refine ih out1 j1 (by omega) ?_
    have ga : (low.val.map fun x ↦ bytes x.val).getD (2 * j.val) [] = bytes a.val := by
      simp [List.getD_eq_getElem?_getD, ← hi2, b2, ha]
    have gb : (low.val.map fun x ↦ bytes x.val).getD (2 * j.val + 1) [] = bytes b.val := by
      simp [List.getD_eq_getElem?_getD, ← hi3, b3, hb]
    rw [level] at ho ⊢
    rw [ho1, List.map_append, ho, hj1, List.range_succ, List.map_append, List.map_singleton,
      List.map_singleton, hv, hi, hc, ga, gb]

theorem level_above.spec (p : Array Std.U8 20#usize) (z first : Std.U32)
    (low : Slice (Array Std.U8 20#usize)) (h : first.val + low.length / 2 ≤ 2 ^ 32) :
    let l := low.val.map fun x ↦ bytes x.val
    tree.level_above p z first low ⦃ r =>
      level r = run ((List.range (l.length / 2)).mapM fun j ↦
        Spec.treeNode (bytes p.val) z.val (first.val + j)
          (l.getD (2 * j) [] ++ l.getD (2 * j + 1) [])) ⦄ := by
  intro l
  rw [tree.level_above]
  refine WP.spec_bind (Usize.div_spec _ (by simp)) fun half hh ↦ ?_
  have hh : half.val = low.val.length / 2 := by simpa using hh
  refine WP.spec_mono (level_above_loop.spec p z first low half hh (by simpa [hh] using h) half.val _
    0#usize (by simp) (by simp [level])) fun r hr ↦ ?_
  rw [hr, run_mapM, hh, List.length_map]

/-- The secret key in the specification's form. -/
def secretKey (k : scheme.SecretKey) : Spec.SecretKey where
  S := bytes k.seed.val
  P := bytes k.p.val
  prf := bytes k.prf.val
  root := bytes k.root.val
  b := k.b.val
  upper := k.upper.val.map level

/-- The shape of a key that `keygen` makes: the number of nodes it keeps of each level. -/
structure Valid (k : scheme.SecretKey) : Prop where
  b_le : k.b.val ≤ 32
  levels : k.upper.val.length = 33 - min 10 k.b.val
  nodes : ∀ i (h : i < k.upper.val.length),
    let z := min 10 k.b.val + i
    (k.upper.val[i]).val.length =
      if z < k.b.val then 2 ^ (k.b.val - z) else if z < 32 then 2 else 1

/-- A computation with a specification returns a value that meets it. -/
theorem exists_ok {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ r => P r ⦄) :
    ∃ r, x = ok r ∧ P r := by
  cases x <;> simp_all

end libxmss.Proofs
