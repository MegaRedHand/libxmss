import Libxmss.Proofs.Lanes.Verify.Load

/-! # From the leaves to the roots -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- `chi` with a mask of ones keeps its first operand, with zeros it XORs the third. -/
theorem chi_ones (a x : UInt64) : a ^^^ (~~~(-1) &&& x) = a := by simp

theorem chi_zero (a x : UInt64) : a ^^^ (~~~0 &&& x) = a ^^^ x := by simp

theorem xor_left (a b : UInt64) : a ^^^ (a ^^^ b) = b := by
  rw [← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]

theorem xor_right (a b : UInt64) : b ^^^ (a ^^^ b) = a := by
  rw [UInt64.xor_comm a b, xor_left]

include K in
/-- `order` keeps the two values where the mask is ones, and swaps them where it is zero. -/
theorem order.spec (keep : S) (a b : Array S 3#usize) :
    lanes.order L keep a b ⦃ r => ∀ k < K.width, ∀ x y, K.Holds a k x → K.Holds b k y →
      (K.lane keep k = -1 → K.Holds r.1 k x ∧ K.Holds r.2 k y) ∧
        (K.lane keep k = 0 → K.Holds r.1 k y ∧ K.Holds r.2 k x) ⦄ := by
  rw [lanes.order]
  refine WP.spec_bind (index.spec a 0#usize (by simp)) fun a0 ha0 ↦ ?_
  refine WP.spec_bind (index.spec b 0#usize (by simp)) fun b0 hb0 ↦ ?_
  refine WP.spec_bind (K.xor a0 b0) fun x0 hx0 ↦ ?_
  refine WP.spec_bind (index.spec a 1#usize (by simp)) fun a1 ha1 ↦ ?_
  refine WP.spec_bind (index.spec b 1#usize (by simp)) fun b1 hb1 ↦ ?_
  refine WP.spec_bind (K.xor a1 b1) fun x1 hx1 ↦ ?_
  refine WP.spec_bind (index.spec a 2#usize (by simp)) fun a2 ha2 ↦ ?_
  refine WP.spec_bind (index.spec b 2#usize (by simp)) fun b2 hb2 ↦ ?_
  refine WP.spec_bind (K.xor a2 b2) fun x2 hx2 ↦ ?_
  refine WP.spec_bind (index.spec _ 0#usize (by simp)) fun y0 hy0 ↦ ?_
  obtain rfl : y0 = x0 := hy0
  refine WP.spec_bind (K.chi a0 keep y0) fun l0 hl0 ↦ ?_
  refine WP.spec_bind (index.spec _ 1#usize (by simp)) fun y1 hy1 ↦ ?_
  obtain rfl : y1 = x1 := hy1
  refine WP.spec_bind (K.chi a1 keep y1) fun l1 hl1 ↦ ?_
  refine WP.spec_bind (index.spec _ 2#usize (by simp)) fun y2 hy2 ↦ ?_
  obtain rfl : y2 = x2 := hy2
  refine WP.spec_bind (K.chi a2 keep y2) fun l2 hl2 ↦ ?_
  refine WP.spec_bind (K.chi b0 keep y0) fun r0 hr0 ↦ ?_
  refine WP.spec_bind (K.chi b1 keep y1) fun r1 hr1 ↦ ?_
  refine WP.spec_bind (K.chi b2 keep y2) fun r2 hr2 ↦ ?_
  rw [WP.spec_ok]
  intro k hk x y hx hy
  have ha0 : a0 = a.val[0]! := ha0
  have ha1 : a1 = a.val[1]! := ha1
  have ha2 : a2 = a.val[2]! := ha2
  have hb0 : b0 = b.val[0]! := hb0
  have hb1 : b1 = b.val[1]! := hb1
  have hb2 : b2 = b.val[2]! := hb2
  rw [Lawful.Holds, ← ha0, ← ha1, ← ha2] at hx
  rw [Lawful.Holds, ← hb0, ← hb1, ← hb2] at hy
  replace hl0 := hl0 k hk; replace hl1 := hl1 k hk; replace hl2 := hl2 k hk
  replace hr0 := hr0 k hk; replace hr1 := hr1 k hk; replace hr2 := hr2 k hk
  rw [hx0 k hk] at hl0 hr0
  rw [hx1 k hk] at hl1 hr1
  rw [hx2 k hk] at hl2 hr2
  constructor <;> intro h <;> rw [h] at hl0 hl1 hl2 hr0 hr1 hr2
  · simp only [chi_ones] at hl0 hl1 hl2 hr0 hr1 hr2
    rw [← hl0, ← hl1, ← hl2] at hx
    rw [← hr0, ← hr1, ← hr2] at hy
    exact ⟨hx, hy⟩
  · simp only [chi_zero, xor_left, xor_right] at hl0 hl1 hl2 hr0 hr1 hr2
    rw [← hr0, ← hr1, ← hr2] at hx
    rw [← hl0, ← hl1, ← hl2] at hy
    exact ⟨hy, hx⟩

/-- What `climb_level` loads for lane `l`. -/
structure ClimbLane (c : lanes.Claim) (z : ℕ) (sibling : Array Std.U64 3#usize)
    (keep parent : Std.U64) : Prop where
  sibling : sibling = c.path.val[z]!
  keep : word keep = if c.key.e.val / 2 ^ z % 2 = 0 then -1 else 0
  parent : word parent = field (c.key.e.val / 2 ^ (z + 1))

omit [Inhabited S] in
include K in
theorem climb_level_loop.spec (n : ℕ) (claims : Slice lanes.Claim) (h : 0 < claims.length)
    (z : Std.U32) (hz : z.val < 32) (s : Array (Array Std.U64 3#usize) 8#usize)
    (keep parent : Array Std.U64 8#usize) (k : Std.Usize) (hn : k.val + n = K.width)
    (hs : ∀ l < k.val, l < claims.length →
      ClimbLane claims.val[l]! z.val s.val[l]! keep.val[l]! parent.val[l]!) :
    lanes.climb_level_loop L claims z s keep parent k ⦃ r => ∀ l < K.width, l < claims.length →
      ClimbLane claims.val[l]! z.val r.1.val[l]! r.2.1.val[l]! r.2.2.val[l]! ⦄ := by
  have h8 := K.width_le
  induction n generalizing s keep parent k with
  | zero =>
    rw [lanes.climb_level_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    rwa [show k.val = K.width by omega] at hs
  | succ n ih =>
    rw [lanes.climb_level_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (claim_of.spec claims k h) fun c hc ↦ ?_
    refine WP.spec_bind (U32.ShiftRight_spec c.key.e z hz) fun i hi ↦ ?_
    have hi : i.val = c.key.e.val / 2 ^ z.val := by rw [hi.1, Nat.shiftRight_eq_div_pow]
    simp only [lift, bind_ok]
    have hcz : (UScalar.cast .Usize z).val = z.val := U32.cast_Usize_val_eq z
    refine WP.spec_bind (index.spec c.path _ (by rw [hcz]; simpa using hz)) fun a ha ↦ ?_
    rw [hcz] at ha
    refine WP.spec_bind (update.spec s k a (by simp; omega)) fun s1 hs1 ↦ ?_
    have hand : (i &&& 1#u32 = 0#u32) ↔ c.key.e.val / 2 ^ z.val % 2 = 0 := by
      rw [← hi, UScalar.eq_equiv, UScalar.val_and]
      simp [Nat.and_one_is_mod]
    refine WP.spec_bind (Pₘ := fun x : Std.U64 ↦
      word x = if c.key.e.val / 2 ^ z.val % 2 = 0 then -1 else 0) ?_ fun x hx ↦ ?_
    · by_cases hb : c.key.e.val / 2 ^ z.val % 2 = 0
      · rw [ite_eq_left (hand.2 hb), ite_eq_left hb, WP.spec_ok]; rfl
      · rw [ite_eq_right (mt hand.1 hb), ite_eq_right hb, WP.spec_ok]; rfl
    refine WP.spec_bind (update.spec keep k x (by simp; omega)) fun keep1 hk1' ↦ ?_
    refine WP.spec_bind (U32.div_spec i (by simp)) fun j hj ↦ ?_
    have hj : j.val = c.key.e.val / 2 ^ (z.val + 1) := by
      rw [hj, hi, Nat.div_div_eq_div_mul, pow_succ]; rfl
    refine WP.spec_bind (swap.spec j) fun y hy ↦ ?_
    refine WP.spec_bind (update.spec parent k y (by simp; omega)) fun parent1 hp1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    refine ih s1 keep1 parent1 k1 (by omega) fun l hl hlc ↦ ?_
    rw [hs1, hk1', hp1]
    by_cases hlk : l = k.val
    · subst hlk
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ← hc hlc]
      exact ⟨ha, hx, by rw [hy, hj]⟩
    · rw [ite_eq_right hlk, ite_eq_right hlk, ite_eq_right hlk]
      exact hs l (by omega) hlc

include K in
/-- A level of the climb is the specification's in every lane with a claim. -/
theorem climb_level.spec (p : Array S 3#usize) (claims : Slice lanes.Claim)
    (h : 0 < claims.length) (z : Std.U32) (hz : z.val < 32) (v : Array S 3#usize) :
    lanes.climb_level L p claims z v ⦃ r => ∀ k < K.width, k < claims.length → ∀ P path x : Bytes,
      K.Holds p k P → Holds (claims.val[k]!).path.val[z.val]! (Wots.chunk path z.val) →
      K.Holds v k x →
      K.Holds r k (climbStep P path (claims.val[k]!).key.e.val x z.val) ⦄ := by
  have h8 := K.width_le
  rw [lanes.climb_level]
  refine WP.spec_bind (climb_level_loop.spec K _ claims h z hz _ _ _ 0#usize (by simp; rfl)
    fun l hl ↦ by simp at hl) ?_
  rintro ⟨s, keep, parent⟩ hs
  simp only [lift, bind_ok]
  refine WP.spec_bind (K.load _ 0#usize (by simp; omega)) fun t ht ↦ ?_
  refine WP.spec_bind (lanes_load.spec K s) fun a ha ↦ ?_
  refine WP.spec_bind (order.spec K t v a) ?_
  rintro ⟨l, r⟩ hlr
  refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun z1 hz1 ↦ ?_
  have hz1 : z1.val = z.val + 1 := by simpa using hz1
  refine WP.spec_bind (K.load _ 0#usize (by simp; omega)) fun j hj ↦ ?_
  refine WP.spec_mono (lanes_nodes.spec K p l r z1 j) fun o ho k hk hkc P path x hP hpath hx ↦ ?_
  obtain ⟨q1, q2, q3⟩ := hs k hk hkc
  dsimp only at q1 q2 q3
  have ht := ht k hk
  have hj := hj k hk
  rw [Array.val_to_slice, show (0#usize).val + k = k by simp] at ht hj
  rw [q2] at ht
  rw [q3] at hj
  have hy := ha k hk _ (by rw [q1]; exact hpath)
  have hlt : (claims.val[k]!).key.e.val / 2 ^ (z.val + 1) < 2 ^ 32 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (by scalar_tac)
  obtain ⟨o1, o2⟩ := hlr k hk _ _ hx hy
  rw [climbStep, ← hz1]
  rw [← hz1] at hlt hj
  by_cases hb : (claims.val[k]!).key.e.val / 2 ^ z.val % 2 = 0
  · rw [ite_eq_left hb] at ht ⊢
    exact ho k hk P _ _ _ hlt hP (o1 ht).1 (o1 ht).2 hj
  · rw [ite_eq_right hb] at ht ⊢
    exact ho k hk P _ _ _ hlt hP (o2 ht).1 (o2 ht).2 hj

include K in
theorem lanes_climb_loop.spec (n : ℕ) (p : Array S 3#usize) (claims : Slice lanes.Claim)
    (h : 0 < claims.length) (v : Array S 3#usize) (z : Std.U32) (hz : z.val + n = 32) :
    lanes.climb_loop L p claims v z ⦃ r => ∀ k < K.width, k < claims.length → ∀ P path x : Bytes,
      K.Holds p k P → (∀ z < 32, Holds (claims.val[k]!).path.val[z]! (Wots.chunk path z)) →
      K.Holds v k x → K.Holds r k ((List.range' z.val n).foldl
        (climbStep P path (claims.val[k]!).key.e.val) x) ⦄ := by
  induction n generalizing v z with
  | zero =>
    rw [lanes.climb_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact fun k _ _ P path x _ _ hx ↦ hx
  | succ n ih =>
    rw [lanes.climb_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (climb_level.spec K p claims h z (by omega) v) fun v1 hv1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun z1 hz1 ↦ ?_
    have hz1 : z1.val = z.val + 1 := by simpa using hz1
    refine WP.spec_mono (ih v1 z1 (by omega)) fun r hr k hk hkc P path x hP hpath hx ↦ ?_
    rw [List.range'_succ, List.foldl_cons, ← hz1]
    exact hr k hk hkc P path _ hP hpath
      (hv1 k hk hkc P path x hP (hpath _ (by omega)) hx)

/-- The specification's climb, as a fold. -/
theorem run_climb (P path x : Bytes) (e : ℕ) (h : path.length = 640) :
    run (Spec.climb (Spec.treeNode P) x e (Spec.chunks path 20)) =
      (List.range' 0 32).foldl (climbStep P path e) x := by
  rw [Spec.climb, Tree.run_foldlM, Spec.chunks, Tree.toChunks_eq 20 (by decide) 32 _ (by simp [h]),
    Tree.zipIdx_map_range, List.foldl_map, List.range_eq_range']
  rfl

end libxmss.Proofs
