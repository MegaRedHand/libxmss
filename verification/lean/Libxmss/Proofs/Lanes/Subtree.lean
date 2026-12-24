import Libxmss.Proofs.Lanes.Subtree.Levels

/-! # The subtree that the engine builds is the specification's -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

open Keygen (node)

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- `t` holds the levels 0 to `height` above the `2^height` leaves from `f * 2^height` on. -/
def TreeHolds (t : Array (Array Std.U64 3#usize) 2048#usize) (P seed : Bytes)
    (height f : ℕ) : Prop :=
  ∀ z ≤ height, ∀ j < 2 ^ (height - z),
    Holds t.val[2048 - 2048 / 2 ^ z + j]! (node P seed z (f * 2 ^ (height - z) + j))

/-- A level ends before the next one, and so before all later ones, starts. -/
theorem level_disjoint : ∀ h < 11, ∀ z ≤ h, ∀ y < z,
    2048 - 2048 / 2 ^ y + 2 ^ (h - y) ≤ 2048 - 2048 / 2 ^ z := by decide +kernel

theorem level_fits : ∀ h < 11, ∀ z ≤ h, 2048 - 2048 / 2 ^ z + 2 ^ (h - z) ≤ 2048 := by
  decide +kernel

theorem level_start.spec (z : Std.U32) (h : z.val ≤ 10) :
    lanes.level_start z ⦃ r => r.val = 2048 - 2048 / 2 ^ z.val ⦄ := by
  rw [lanes.level_start]
  refine WP.spec_bind (Usize.ShiftRight_spec 2048#usize z (by
    rcases System.Platform.numBits_eq with h | h <;> omega)) fun i hi ↦ ?_
  have hi : i.val = 2048 / 2 ^ z.val := by rw [hi.1, Nat.shiftRight_eq_div_pow]; rfl
  have := Nat.div_le_self 2048 (2 ^ z.val)
  refine WP.spec_mono (UScalar.sub_spec (by rw [hi]; exact this)) fun r hr ↦ ?_
  rw [hr.1, hi]; rfl

/-- `1 << n`, for the number of nodes of a level. -/
theorem shift_one.spec (n : Std.U32) (h : n.val ≤ 10) :
    (1#usize <<< n : Result Std.Usize) ⦃ r => r.val = 2 ^ n.val ⦄ := by
  refine WP.spec_mono (Usize.ShiftLeft_spec 1#usize n (by
    rcases System.Platform.numBits_eq with h | h <;> omega)) fun r hr ↦ ?_
  have h1 : 2 ^ n.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h
  have h2 : 2 ^ 32 ≤ Usize.size := by
    rw [Usize.size, Usize.numBits]
    exact Nat.pow_le_pow_right (by decide) (by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])
  rw [hr.1, Nat.shiftLeft_eq, show (1#usize).val = 1 from rfl, Nat.one_mul,
    Nat.mod_eq_of_lt (by omega)]

include K in
/-- Level `z + 1` is written from level `z`, and the rest stays. -/
theorem lanes_level.spec (p : Array Std.U64 3#usize) (P seed : Bytes) (hp : Holds p P)
    (first height z : Std.U32) (f z' : ℕ) (hh : height.val ≤ 10)
    (hf : first.val = f * 2 ^ height.val) (hz : z.val = z' + 1) (hle : z.val ≤ height.val)
    (t : Tree) (ht : ∀ j < 2 ^ (height.val - z'), Holds t.val[2048 - 2048 / 2 ^ z' + j]!
      (node P seed z' (f * 2 ^ (height.val - z') + j))) :
    lanes.level L p first height z t ⦃ t' =>
      Wrote t t' (2048 - 2048 / 2 ^ z.val) 0 (2 ^ (height.val - z.val))
        (fun j ↦ node P seed z.val (f * 2 ^ (height.val - z.val) + j)) ⦄ := by
  rw [lanes.level]
  refine WP.spec_bind (UScalar.sub_spec (by scalar_tac)) fun i hi ↦ ?_
  have hi : i.val = z' := by have := hi.1; simp at this; omega
  refine WP.spec_bind (level_start.spec i (by omega)) fun below hb ↦ ?_
  refine WP.spec_bind (level_start.spec z (by omega)) fun a ha ↦ ?_
  refine WP.spec_bind (UScalar.sub_spec hle) fun i1 hi1 ↦ ?_
  refine WP.spec_bind (shift_one.spec i1 (by omega)) fun count hc ↦ ?_
  rw [hi1.1] at hc
  have h2 : 2 ^ (height.val - z') = 2 * 2 ^ (height.val - z.val) := by
    rw [← pow_succ']; congr 1; omega
  have hd := level_disjoint height.val (by omega) z.val hle z' (by omega)
  have hl := level_fits height.val (by omega) z.val hle
  have hg : first.val / 2 ^ z.val = f * 2 ^ (height.val - z.val) := by
    rw [hf, show 2 ^ height.val = 2 ^ (height.val - z.val) * 2 ^ z.val by
      rw [← pow_add]; congr 1; omega, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have h10 : 2 ^ (height.val - z.val) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [h2] at hd ht
  rw [hi] at hb
  rw [← ha, ← hc]
  refine level_loop.spec K _ p P seed hp first z z' _ hz (by omega) (by rw [hg, hc]) a below count
    (by omega) (by omega) (by omega) t (fun i h ↦ ?_) 0#usize le_rfl
  rw [hb, hc]
  have := ht i (by omega)
  rwa [Nat.mul_left_comm] at this

include K in
theorem subtree_loop.spec (n : ℕ) (p : Array Std.U64 3#usize) (P seed : Bytes) (hp : Holds p P)
    (first height : Std.U32) (f : ℕ) (hh : height.val ≤ 10) (hf : first.val = f * 2 ^ height.val)
    (t : Tree) (z : Std.U32) (h0 : 0 < z.val) (hn : z.val + n = height.val + 1)
    (ht : ∀ y < z.val, ∀ j < 2 ^ (height.val - y), Holds t.val[2048 - 2048 / 2 ^ y + j]!
      (node P seed y (f * 2 ^ (height.val - y) + j))) :
    lanes.subtree_loop L first height t p z ⦃ t' => TreeHolds t' P seed height.val f ⦄ := by
  induction n generalizing t z with
  | zero =>
    rw [lanes.subtree_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact fun y hy ↦ ht y (by omega)
  | succ n ih =>
    rw [lanes.subtree_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (lanes_level.spec K p P seed hp first height z f (z.val - 1) hh hf
      (by omega) (by omega) t (ht _ (by omega))) fun t1 ht1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun z1 hz1 ↦ ?_
    have hz1 : z1.val = z.val + 1 := by simpa using hz1
    refine ih t1 z1 (by omega) (by omega) fun y hy j hj ↦ ?_
    by_cases hyz : y = z.val
    · subst hyz
      exact ht1.1 j (by omega) hj
    · have := level_disjoint height.val (by omega) z.val (by omega) y (by omega)
      rw [ht1.2 _ (by omega)]
      exact ht y (by omega) j hj

omit [Inhabited S] in
/-- The indices in the lanes beyond the last leaf do not overflow either. -/
theorem Lawful.lanes_fit (first height j : ℕ) (h8 : first + 8 ≤ 2 ^ 32)
    (h : first + 2 ^ height ≤ 2 ^ 32) (hj : j < 2 ^ height) (hd : K.width ∣ j) :
    first + j + K.width ≤ 2 ^ 32 := by
  have hw := K.width_cases
  by_cases h3 : 3 ≤ height
  · have : 8 ∣ 2 ^ height := by simpa using Nat.pow_dvd_pow 2 h3
    have h1 := (Nat.dvd_sub (K.width_dvd.trans this) hd)
    have := Nat.le_of_dvd (by omega) h1
    omega
  · have h4 : 2 ^ height ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    generalize K.width = w at *
    rcases hw with rfl | rfl | rfl | rfl <;> omega

include K in
theorem subtree.spec (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize)
    (first height : Std.U32) (f : ℕ) (hh : height.val ≤ 10) (hf : first.val = f * 2 ^ height.val)
    (h : first.val + 8 ≤ 2 ^ 32)
    (h' : (f + 1) * 2 ^ height.val ≤ 2 ^ 32) (t : Array (Array Std.U64 3#usize) 2048#usize) :
    lanes.subtree L p seed first height t
      ⦃ t' => TreeHolds t' (bytes p.val) (bytes seed.val) height.val f ⦄ := by
  rw [Nat.add_mul, Nat.one_mul, ← hf] at h'
  have h10 : 2 ^ height.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hh
  rw [lanes.subtree]
  refine WP.spec_bind (words_of.spec p) fun p1 hp ↦ ?_
  obtain ⟨s, hs⟩ := seed_words_ok K seed
  rw [hs, bind_ok]
  refine WP.spec_bind (shift_one.spec height hh) fun count hc ↦ ?_
  refine WP.spec_bind (leaf_level_loop.spec K _ p1 _ hp seed s hs first count (by omega)
    (fun j hj hd ↦ K.lanes_fit _ height.val j h h' (by omega) hd) t 0#usize (dvd_zero _) le_rfl)
    fun t1 ht1 ↦ ?_
  refine subtree_loop.spec K height.val p1 _ _ hp first height f hh hf t1 1#u32 (by simp)
    (by simp; omega) fun y hy j hj ↦ ?_
  obtain rfl : y = 0 := by simpa using hy
  have := ht1.1 j (by simp) (by rw [hc]; simpa using hj)
  simpa [hf] using this

end libxmss.Proofs
