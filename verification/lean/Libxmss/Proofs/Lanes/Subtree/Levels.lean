import Libxmss.Proofs.Lanes.Subtree.Leaves

/-! # The levels of a subtree, one after the other in one array

A loop writes `K.width` nodes at a time. Its theorem says which nodes the array gets, and that the
rest of the array stays as it is. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

open Keygen (node)

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- The array of a subtree. -/
abbrev Tree := Array (Array Std.U64 3#usize) 2048#usize

/-- `t'` holds `h j` at `at + j` for `j` in `from..count`, and is `t` elsewhere. -/
def Wrote (t t' : Tree) (start «from» count : ℕ) (h : ℕ → Bytes) : Prop :=
  (∀ j, «from» ≤ j → j < count → Holds t'.val[start + j]! (h j)) ∧
    ∀ i, i < start + «from» ∨ start + count ≤ i → t'.val[i]! = t.val[i]!

/-- Writing up to `mid`, then from `mid` on. -/
theorem Wrote.trans {t t1 t2 : Tree} {start «from» mid count : ℕ} {h : ℕ → Bytes}
    (h1 : Wrote t t1 start «from» (min mid count) h) (h2 : Wrote t1 t2 start mid count h)
    (hm : «from» ≤ mid) : Wrote t t2 start «from» count h := by
  constructor
  · intro j hj hc
    by_cases hjm : j < mid
    · rw [h2.2 _ (by omega)]
      exact h1.1 j hj (by omega)
    · exact h2.1 j (by omega) hc
  · intro i hi
    rw [h2.2 i (by omega), h1.2 i (by omega)]

include K in
theorem scatter_loop.spec (n : ℕ) (v : Array S 3#usize) (t : Tree) («at» count k : Std.Usize)
    (hn : k.val + n = min K.width count.val) (h : «at».val + min K.width count.val ≤ 2048)
    (f : ℕ → Bytes) (hv : ∀ k < K.width, k < count.val → K.Holds v k (f k)) :
    lanes.scatter_loop L v t «at» count k
      ⦃ t' => Wrote t t' «at».val k.val (min K.width count.val) f ⦄ := by
  have h8 := K.width_le
  induction n generalizing t k with
  | zero =>
    rw [lanes.scatter_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    have hw' : Wrote t t «at».val k.val (min K.width count.val) f :=
      ⟨fun j h1 h2 ↦ by omega, fun _ _ ↦ rfl⟩
    by_cases h1 : k < w
    · rw [ite_eq_left h1, ite_eq_right (by scalar_tac), WP.spec_ok]
      exact hw'
    · rw [ite_eq_right h1, WP.spec_ok]
      exact hw'
  | succ n ih =>
    rw [lanes.scatter_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (lane_any.spec K v k (by omega)) fun a ha ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i hi ↦ ?_
    refine WP.spec_bind (update.spec t i a (by simp; omega)) fun t1 ht1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    refine WP.spec_mono (ih t1 k1 (by omega)) fun t2 ht2 ↦ ?_
    refine Wrote.trans (mid := k1.val) ⟨fun j h1 h2 ↦ ?_, fun j hj ↦ ?_⟩ ht2 (by omega)
    · obtain rfl : j = k.val := by omega
      rw [ht1, ite_eq_left hi.symm]
      exact ha _ (hv _ (by omega) (by omega))
    · rw [ht1, ite_eq_right (by omega)]

include K in
/-- `scatter` at `start + j` writes the lanes of `v` as the nodes from `j` on. -/
theorem scatter.spec (v : Array S 3#usize) (t : Tree) («at» count : Std.Usize) (start j n : ℕ)
    (ha : «at».val = start + j) (hc : count.val = n - j) (hj : j < n) (h : start + n ≤ 2048)
    (f : ℕ → Bytes) (hv : ∀ k < K.width, k < count.val → K.Holds v k (f (j + k))) :
    lanes.scatter L v t «at» count ⦃ t' => Wrote t t' start j (min (j + K.width) n) f ⦄ := by
  refine WP.spec_mono (scatter_loop.spec K _ v t «at» count 0#usize (by simp; rfl) (by omega) _ hv)
    fun t' ht ↦ ⟨fun i h1 h2 ↦ ?_, fun i hi ↦ ht.2 i ?_⟩
  · have : Holds _ (f (j + (i - j))) := ht.1 (i - j) (by simp) (by omega)
    rwa [show «at».val + (i - j) = start + i by omega, show j + (i - j) = i by omega] at this
  · have : (0#usize).val = 0 := rfl
    omega

omit [Inhabited S] in
include K in
theorem gather_loop.spec (n : ℕ) (t : Tree) («at» count : Std.Usize)
    (x : Array (Array Std.U64 3#usize) 8#usize) (k : Std.Usize)
    (hn : k.val + n = min K.width count.val) (h : «at».val + 2 * count.val ≤ 2049)
    (hx : ∀ i < k.val, x.val[i]! = t.val[«at».val + 2 * i]!) :
    lanes.gather_loop L t «at» count x k ⦃ x' => ∀ i < K.width, i < count.val →
      x'.val[i]! = t.val[«at».val + 2 * i]! ⦄ := by
  have h8 := K.width_le
  induction n generalizing x k with
  | zero =>
    rw [lanes.gather_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    by_cases h1 : k < w
    · rw [ite_eq_left h1, ite_eq_right (by scalar_tac), WP.spec_ok]
      exact fun i _ _ ↦ hx i (by omega)
    · rw [ite_eq_right h1, WP.spec_ok]
      exact fun i _ _ ↦ hx i (by omega)
  | succ n ih =>
    rw [lanes.gather_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (UScalar.mul_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
    have hi1 : i1.val = 2 * k.val := by simpa using hi1
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i2 hi2 ↦ ?_
    refine WP.spec_bind (index.spec t i2 (by simp; omega)) fun a ha ↦ ?_
    refine WP.spec_bind (update.spec x k a (by simp; omega)) fun x1 hx1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    refine ih x1 k1 (by omega) fun i hi ↦ ?_
    rw [hx1]
    by_cases hik : i = k.val
    · rw [ite_eq_left hik, ha, hi2, hi1, hik]
    · rw [ite_eq_right hik, hx i (by omega)]

include K in
theorem gather.spec (t : Tree) («at» count : Std.Usize) (h : «at».val + 2 * count.val ≤ 2049) :
    lanes.gather L t «at» count ⦃ r => ∀ k < K.width, k < count.val → ∀ x,
      Holds t.val[«at».val + 2 * k]! x → K.Holds r k x ⦄ := by
  rw [lanes.gather]
  refine WP.spec_bind (gather_loop.spec K _ t «at» count _ 0#usize (by simp; rfl) h
    (fun i hi ↦ by simp at hi)) fun x hx ↦ ?_
  refine WP.spec_mono (lanes_load.spec K x) fun r hr k hk hc y hy ↦ ?_
  exact hr k hk y (by rwa [hx k hk hc])

include K in
theorem leaf_level_loop.spec (n : ℕ) (p : Array Std.U64 3#usize) (P : Bytes) (hp : Holds p P)
    (seed : Array Std.U8 32#usize) (s : Array Std.U64 4#usize) (hs : lanes.seed_words seed = ok s)
    (first : Std.U32) (count : Std.Usize) (hc : count.val ≤ 1024)
    (hf : ∀ j < count.val, K.width ∣ j → first.val + j + K.width ≤ 2 ^ 32)
    (t : Tree) (j : Std.Usize) (hj : K.width ∣ j.val) (hn : count.val - j.val ≤ n) :
    lanes.leaf_level_loop L p s first count t j ⦃ t' =>
      Wrote t t' 0 j.val count.val (fun i ↦ node P (bytes seed.val) 0 (first.val + i)) ⦄ := by
  have h0 := K.width_pos
  have h8 := K.width_le
  induction n generalizing t j with
  | zero =>
    rw [lanes.leaf_level_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨fun _ _ _ ↦ by omega, fun _ _ ↦ rfl⟩
  | succ n ih =>
    rw [lanes.leaf_level_loop]
    by_cases hlt : j < count
    · have hlt' : j.val < count.val := by scalar_tac
      have := hf j.val hlt' hj
      have hcj := cast_u32.spec j (by omega)
      rw [ite_eq_left hlt]
      simp only [lift, bind_ok]
      refine WP.spec_bind (UScalar.add_spec (by rw [hcj]; scalar_tac)) fun i1 hi1 ↦ ?_
      rw [hcj] at hi1
      refine WP.spec_bind (lanes_leaves.spec K p P hp seed s hs i1 (by omega)) fun v hv ↦ ?_
      refine WP.spec_bind (UScalar.sub_spec (by omega)) fun i2 hi2 ↦ ?_
      refine WP.spec_bind (scatter.spec K v t j i2 0 j.val count.val (by omega) hi2.1 hlt'
        (by omega) (fun i ↦ node P (bytes seed.val) 0 (first.val + i)) fun k hk _ ↦ ?_) fun t1 ht1 ↦ ?_
      · rw [← Nat.add_assoc, ← hi1]
        exact hv k hk
      refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun j1 hj1 ↦ ?_
      rw [hw] at hj1
      refine WP.spec_mono (ih t1 j1 (by rw [hj1]; exact Dvd.dvd.add hj (dvd_refl _)) (by omega))
        fun t2 ht2 ↦ ?_
      exact Wrote.trans (by rwa [hj1]) ht2 (by omega)
    · rw [ite_eq_right hlt, WP.spec_ok]
      have : ¬ j.val < count.val := by scalar_tac
      exact ⟨fun _ _ _ ↦ by omega, fun _ _ ↦ rfl⟩

include K in
/-- The loop of level `z + 1`, whose nodes go to `at`, from level `z`, whose nodes are at
`below`. -/
theorem level_loop.spec (n : ℕ) (p : Array Std.U64 3#usize) (P seed : Bytes) (hp : Holds p P)
    (first z : Std.U32) (z' g : ℕ) (hz : z.val = z' + 1) (hz' : z.val < 32)
    (hg : first.val / 2 ^ z.val = g) («at» below count : Std.Usize) (hc : count.val ≤ 1024)
    (hb : below.val + 2 * count.val ≤ «at».val) (ha : «at».val + count.val ≤ 2048)
    (t : Tree) (ht : ∀ i < 2 * count.val, Holds t.val[below.val + i]! (node P seed z' (2 * g + i)))
    (j : Std.Usize) (hn : count.val - j.val ≤ n) :
    lanes.level_loop L p first z t below «at» count j ⦃ t' =>
      Wrote t t' «at».val j.val count.val (fun i ↦ node P seed z.val (g + i)) ⦄ := by
  have h0 := K.width_pos
  have h8 := K.width_le
  induction n generalizing t j with
  | zero =>
    rw [lanes.level_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨fun _ _ _ ↦ by omega, fun _ _ ↦ rfl⟩
  | succ n ih =>
    rw [lanes.level_loop]
    by_cases hlt : j < count
    · have hlt' : j.val < count.val := by scalar_tac
      have hcj := cast_u32.spec j (by omega)
      have hg' : g < 2 ^ 31 := by
        rw [← hg]
        refine Nat.div_lt_of_lt_mul (lt_of_lt_of_le (b := 2 ^ 32) (by scalar_tac) ?_)
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [ite_eq_left hlt]
      simp only [lift, bind_ok]
      refine WP.spec_bind (UScalar.mul_spec (by scalar_tac)) fun i hi ↦ ?_
      have hi : i.val = 2 * j.val := by simpa using hi
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
      refine WP.spec_bind (UScalar.sub_spec (by omega)) fun i2 hi2 ↦ ?_
      refine WP.spec_bind (gather.spec K t i1 i2 (by omega)) fun l hl ↦ ?_
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i3 hi3 ↦ ?_
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i4 hi4 ↦ ?_
      have hi4 : i4.val = i3.val + 1 := by simpa using hi4
      refine WP.spec_bind (gather.spec K t i4 i2 (by omega)) fun r hr ↦ ?_
      refine WP.spec_bind (U32.ShiftRight_spec first z hz') fun i5 hi5 ↦ ?_
      have hi5 : i5.val = g := by rw [hi5.1, Nat.shiftRight_eq_div_pow, hg]
      refine WP.spec_bind (UScalar.add_spec (by rw [hcj]; scalar_tac)) fun i7 hi7 ↦ ?_
      rw [hcj, hi5] at hi7
      refine WP.spec_bind (consecutive.spec K i7 (by omega)) fun x hx ↦ ?_
      refine WP.spec_bind (lanes_splat.spec K p P hp) fun a ha' ↦ ?_
      refine WP.spec_bind (lanes_nodes.spec K a l r z x) fun v hv ↦ ?_
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i8 hi8 ↦ ?_
      refine WP.spec_bind (scatter.spec K v t i8 i2 «at».val j.val count.val hi8 hi2.1 hlt' ha
        (fun i ↦ node P seed z.val (g + i)) fun k hk hkc ↦ ?_) fun t1 ht1 ↦ ?_
      · have e1 := hl k hk hkc _ (by
          rw [show i1.val + 2 * k = below.val + (2 * (j.val + k)) by omega]
          exact ht _ (by omega))
        have e2 := hr k hk hkc _ (by
          rw [show i4.val + 2 * k = below.val + (2 * (j.val + k) + 1) by omega]
          exact ht _ (by omega))
        have := hv k hk P _ _ (i7.val + k) (by omega) (ha' k hk) e1 e2 (hx k hk)
        rw [hz, node, ← hz, Nat.mul_add, Nat.add_assoc, ← Nat.add_assoc g, ← hi7]
        exact this
      refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun j1 hj1 ↦ ?_
      rw [hw] at hj1
      refine WP.spec_mono (ih t1 (fun i h ↦ ?_) j1 (by omega)) fun t2 ht2 ↦ ?_
      · rw [ht1.2 _ (by omega)]
        exact ht i h
      exact Wrote.trans (by rwa [hj1]) ht2 (by omega)
    · rw [ite_eq_right hlt, WP.spec_ok]
      have : ¬ j.val < count.val := by scalar_tac
      exact ⟨fun _ _ _ ↦ by omega, fun _ _ ↦ rfl⟩

end libxmss.Proofs
