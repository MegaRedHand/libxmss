import Libxmss.Proofs.Lanes.Verify.Climb
import Libxmss.Proofs.Vrf.Words

/-! # leanVRF: from the leaves to the roots, in every lane

The lanes beyond the claims repeat claim 0. Nothing is said about them. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.Vrf

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

instance : Inhabited vrf_lanes.Claim :=
  ⟨⟨Array.repeat 5#usize 0#u64, 0#u64, Array.repeat 33#usize (Array.repeat 5#usize 0#u64)⟩⟩

/-- Value `i` of a proof: the secret, then the siblings from the leaf up. -/
def value (proof : Bytes) (i : ℕ) : Bytes := (proof.drop (40 * i)).take 40

/-- A level of the specification's climb. -/
def climbStep (slot : ℕ) (proof x : Bytes) (z : ℕ) : Bytes :=
  if (slot >>> z) % 2 == 0 then LeanVrf.node x (value proof (z + 1))
  else LeanVrf.node (value proof (z + 1)) x

theorem claim_of.spec (claims : Slice vrf_lanes.Claim) (k : Std.Usize) (h : 0 < claims.length) :
    vrf_lanes.claim_of claims k ⦃ c => k.val < claims.length → c = claims.val[k.val]! ⦄ := by
  rw [vrf_lanes.claim_of]
  by_cases hk : k < claims.len
  · simp only [hk, ite_true]
    exact WP.spec_mono (slice_index.spec claims k (by scalar_tac)) fun c hc _ ↦ hc
  · simp only [hk, ite_false]
    exact WP.spec_mono (slice_index.spec claims 0#usize (by simpa using h))
      fun c _ hk' ↦ absurd hk' (by scalar_tac)

/-- What `climb` loads for the lane of the claim `c`. -/
structure ClimbLane (c : vrf_lanes.Claim) (z : ℕ) (sibling : Array Std.U64 5#usize)
    (keep : Std.U64) : Prop where
  sibling : sibling = c.values.val[z + 1]!
  keep : word keep = if (c.slot.val >>> z) % 2 = 0 then -1 else 0

omit [Inhabited S] in
include K in
theorem climb_loop0.spec (n : ℕ) (claims : Slice vrf_lanes.Claim) (h : 0 < claims.length)
    (z : Std.Usize) (hz : z.val < 32) (s : Array (Array Std.U64 5#usize) 8#usize)
    (keep : Array Std.U64 8#usize) (k : Std.Usize) (hn : k.val + n = K.width)
    (hs : ∀ l < k.val, l < claims.length →
      ClimbLane claims.val[l]! z.val s.val[l]! keep.val[l]!) :
    vrf_lanes.climb_loop0 L claims z s keep k ⦃ r => ∀ l < K.width, l < claims.length →
      ClimbLane claims.val[l]! z.val r.1.val[l]! r.2.val[l]! ⦄ := by
  have h8 := K.width_le
  induction n generalizing s keep k with
  | zero =>
    rw [vrf_lanes.climb_loop0]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    rwa [show k.val = K.width by omega] at hs
  | succ n ih =>
    rw [vrf_lanes.climb_loop0]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (claim_of.spec claims k h) fun c hc ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun z1 hz1 ↦ ?_
    have hz1 : z1.val = z.val + 1 := by simpa using hz1
    refine WP.spec_bind (index.spec c.values z1 (by simp; omega)) fun a ha ↦ ?_
    rw [hz1] at ha
    refine WP.spec_bind (update.spec s k a (by simp; omega)) fun s1 hs1 ↦ ?_
    refine WP.spec_bind (U64.ShiftRight_spec c.slot z (by omega)) fun i hi ↦ ?_
    simp only [lift, bind_ok]
    have hand : (i &&& 1#u64 = 0#u64) ↔ (c.slot.val >>> z.val) % 2 = 0 := by
      rw [← hi.1, UScalar.eq_equiv, UScalar.val_and]
      simp [Nat.and_one_is_mod]
    refine WP.spec_bind (Pₘ := fun x : Std.U64 ↦
      word x = if (c.slot.val >>> z.val) % 2 = 0 then -1 else 0) ?_ fun x hx ↦ ?_
    · by_cases hb : (c.slot.val >>> z.val) % 2 = 0
      · rw [ite_eq_left (hand.2 hb), ite_eq_left hb, WP.spec_ok]; rfl
      · rw [ite_eq_right (mt hand.1 hb), ite_eq_right hb, WP.spec_ok]; rfl
    refine WP.spec_bind (update.spec keep k x (by simp; omega)) fun keep1 hk1' ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    refine ih s1 keep1 k1 (by omega) fun l hl hlc ↦ ?_
    rw [hs1, hk1']
    by_cases hlk : l = k.val
    · subst hlk
      rw [ite_eq_left rfl, ite_eq_left rfl, ← hc hlc]
      exact ⟨ha, hx⟩
    · rw [ite_eq_right hlk, ite_eq_right hlk]
      exact hs l (by omega) hlc

include K in
/-- `climb` chooses the left and the right child of each lane with a mask. -/
theorem climb_loop1.spec (n : ℕ) (v s : Array S 5#usize) (keep : S) (left right : Array S 5#usize)
    (i : Std.Usize) (hn : i.val + n = 5)
    (hl : ∀ j < i.val, ∀ k < K.width, K.lane left.val[j]! k = K.lane v.val[j]! k ^^^
      (~~~K.lane keep k &&& (K.lane v.val[j]! k ^^^ K.lane s.val[j]! k)))
    (hr : ∀ j < i.val, ∀ k < K.width, K.lane right.val[j]! k = K.lane s.val[j]! k ^^^
      (~~~K.lane keep k &&& (K.lane v.val[j]! k ^^^ K.lane s.val[j]! k))) :
    vrf_lanes.climb_loop1 L v s keep left right i ⦃ r => ∀ k < K.width, ∀ x y,
      LaneHolds K v k x → LaneHolds K s k y →
      (K.lane keep k = -1 → LaneHolds K r.1 k x ∧ LaneHolds K r.2 k y) ∧
        (K.lane keep k = 0 → LaneHolds K r.1 k y ∧ LaneHolds K r.2 k x) ⦄ := by
  induction n generalizing left right i with
  | zero =>
    rw [vrf_lanes.climb_loop1, ite_eq_right (by scalar_tac), WP.spec_ok]
    rw [show i.val = 5 by omega] at hl hr
    rintro k hk x y ⟨x1, x2⟩ ⟨y1, y2⟩
    constructor <;> intro h <;> refine ⟨⟨?_, fun j hj ↦ ?_⟩, ?_, fun j hj ↦ ?_⟩ <;>
      first
      | assumption
      | simp only [hl j hj k hk, hr j hj k hk, h, chi_ones, chi_zero, xor_left, xor_right,
          x2 j hj, y2 j hj]
  | succ n ih =>
    rw [vrf_lanes.climb_loop1, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (index.spec v i (by simp; omega)) fun t ht ↦ ?_
    refine WP.spec_bind (index.spec s i (by simp; omega)) fun t1 ht1 ↦ ?_
    refine WP.spec_bind (K.xor t t1) fun x hx ↦ ?_
    refine WP.spec_bind (K.chi t keep x) fun t2 ht2 ↦ ?_
    refine WP.spec_bind (update.spec left i t2 (by simp; omega)) fun a ha ↦ ?_
    refine WP.spec_bind (K.chi t1 keep x) fun t3 ht3 ↦ ?_
    refine WP.spec_bind (update.spec right i t3 (by simp; omega)) fun a1 ha1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
    have hi1 : i1.val = i.val + 1 := by simpa using hi1
    subst ht ht1
    exact ih a a1 i1 (by omega)
      (fill (f := fun j a ↦ ∀ k < K.width, K.lane a k = K.lane v.val[j]! k ^^^
        (~~~K.lane keep k &&& (K.lane v.val[j]! k ^^^ K.lane s.val[j]! k))) ha hi1
        (fun k hk ↦ by rw [ht2 k hk, hx k hk]) hl)
      (fill (f := fun j a ↦ ∀ k < K.width, K.lane a k = K.lane s.val[j]! k ^^^
        (~~~K.lane keep k &&& (K.lane v.val[j]! k ^^^ K.lane s.val[j]! k))) ha1 hi1
        (fun k hk ↦ by rw [ht3 k hk, hx k hk]) hr)

include K in
/-- A level of the climb is the specification's in every lane with a claim. -/
theorem climb.spec (claims : Slice vrf_lanes.Claim) (h : 0 < claims.length) (z : Std.Usize)
    (hz : z.val < 32) (v : Array S 5#usize) :
    vrf_lanes.climb L claims z v ⦃ r => ∀ k < K.width, k < claims.length → ∀ proof x : Bytes,
      Holds (claims.val[k]!).values.val[z.val + 1]! (value proof (z.val + 1)) →
      LaneHolds K v k x →
      LaneHolds K r k (climbStep (claims.val[k]!).slot.val proof x z.val) ⦄ := by
  have h8 := K.width_le
  rw [vrf_lanes.climb]
  refine WP.spec_bind (climb_loop0.spec K _ claims h z hz _ _ 0#usize (by simp; rfl)
    fun l hl ↦ by simp at hl) ?_
  rintro ⟨s, keep⟩ hs
  refine WP.spec_bind (load.spec K s) fun a ha ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (K.load _ 0#usize (by simp; omega)) fun t ht ↦ ?_
  refine WP.spec_bind (climb_loop1.spec K 5 v a t v a 0#usize (by simp)
    (fun j hj ↦ by simp at hj) fun j hj ↦ by simp at hj) ?_
  rintro ⟨l, r⟩ hlr
  refine WP.spec_mono (nodes.spec K l r) fun o ho k hk hkc proof x hy hx ↦ ?_
  obtain ⟨q1, q2⟩ := hs k hk hkc
  dsimp only at q1 q2
  have ht := ht k hk
  rw [Array.val_to_slice, show (0#usize).val + k = k by simp, q2] at ht
  obtain ⟨o1, o2⟩ := hlr k hk _ _ hx (ha k hk _ (by rw [q1]; exact hy))
  rw [climbStep]
  by_cases hb : ((claims.val[k]!).slot.val >>> z.val) % 2 = 0
  · rw [ite_eq_left hb] at ht
    rw [ite_eq_left (by simpa using hb)]
    exact ho k hk _ _ (o1 ht).1 (o1 ht).2
  · rw [ite_eq_right hb] at ht
    rw [ite_eq_right (by simpa using hb)]
    exact ho k hk _ _ (o2 ht).1 (o2 ht).2

include K in
/-- The levels from `z` on. -/
theorem verify_loop1.spec (n : ℕ) (claims : Slice vrf_lanes.Claim) (h : 0 < claims.length)
    (v : Array S 5#usize) (z : Std.Usize) (hz : z.val + n = 32) :
    vrf_lanes.verify_loop1 L claims v z ⦃ r => ∀ k < K.width, k < claims.length →
      ∀ proof x : Bytes, (∀ i < 33, Holds (claims.val[k]!).values.val[i]! (value proof i)) →
      LaneHolds K v k x → LaneHolds K r k ((List.range' z.val n).foldl
        (climbStep (claims.val[k]!).slot.val proof) x) ⦄ := by
  induction n generalizing v z with
  | zero =>
    rw [vrf_lanes.verify_loop1, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact fun k _ _ proof x _ hx ↦ hx
  | succ n ih =>
    rw [vrf_lanes.verify_loop1, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (climb.spec K claims h z (by omega) v) fun v1 hv1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun z1 hz1 ↦ ?_
    have hz1 : z1.val = z.val + 1 := by simpa using hz1
    refine WP.spec_mono (ih v1 z1 (by omega)) fun r hr k hk hkc proof x hp hx ↦ ?_
    rw [List.range'_succ, List.foldl_cons, ← hz1]
    exact hr k hk hkc proof _ hp (hv1 k hk hkc proof x (hp _ (by omega)) hx)

end libxmss.Proofs.Vrf
