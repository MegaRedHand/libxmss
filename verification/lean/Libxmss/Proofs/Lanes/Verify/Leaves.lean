import Libxmss.Proofs.Lanes.Verify.Load

/-! # The keys of the claims, and their leaves from the ends of the chains -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

omit [Inhabited S] in
include K in
theorem load_keys_loop.spec (n : ℕ) (claims : Slice lanes.Claim) (h : 0 < claims.length)
    (p : Array (Array Std.U64 3#usize) 8#usize) (e : Array Std.U64 8#usize) (k : Std.Usize)
    (hn : k.val + n = K.width)
    (hp : ∀ l < k.val, l < claims.length → p.val[l]! = (claims.val[l]!).key.p)
    (he : ∀ l < k.val, l < claims.length → word e.val[l]! = field (claims.val[l]!).key.e.val) :
    lanes.load_keys_loop L claims p e k ⦃ r =>
      (∀ l < K.width, l < claims.length → r.1.val[l]! = (claims.val[l]!).key.p) ∧
      ∀ l < K.width, l < claims.length →
        word r.2.val[l]! = field (claims.val[l]!).key.e.val ⦄ := by
  have h8 := K.width_le
  induction n generalizing p e k with
  | zero =>
    rw [lanes.load_keys_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    rw [show k.val = K.width by omega] at hp he
    exact ⟨hp, he⟩
  | succ n ih =>
    rw [lanes.load_keys_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (claim_of.spec claims k h) fun c hc ↦ ?_
    refine WP.spec_bind (update.spec p k _ (by simp; omega)) fun p1 hp1 ↦ ?_
    refine WP.spec_bind (swap.spec _) fun y hy ↦ ?_
    refine WP.spec_bind (update.spec e k y (by simp; omega)) fun e1 he1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    exact ih p1 e1 k1 (by omega)
      (fill (f := fun l a ↦ l < claims.length → a = (claims.val[l]!).key.p) hp1 hk1
        (fun hl ↦ by rw [hc hl]) hp)
      (fill (f := fun l a ↦ l < claims.length → word a = field (claims.val[l]!).key.e.val) he1 hk1
        (fun hl ↦ by rw [hy, hc hl]) he)

include K in
/-- The keys of the claims, in their lanes. -/
theorem load_keys.spec (claims : Slice lanes.Claim) (h : 0 < claims.length) :
    lanes.load_keys L claims ⦃ r => ∀ k < K.width, k < claims.length →
      (∀ P, Holds (claims.val[k]!).key.p P → K.Holds r.1 k P) ∧
        K.lane r.2 k = field (claims.val[k]!).key.e.val ⦄ := by
  have h8 := K.width_le
  rw [lanes.load_keys]
  refine WP.spec_bind (load_keys_loop.spec K _ claims h _ _ 0#usize (by simp; rfl)
    (fun l hl ↦ by simp at hl) fun l hl ↦ by simp at hl) ?_
  rintro ⟨p, e⟩ ⟨hp, he⟩
  refine WP.spec_bind (lanes_load.spec K p) fun p1 hp1 ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (K.load _ 0#usize (by simp; omega)) fun e1 he1 ↦ ?_
  rw [WP.spec_ok]
  refine fun k hk hc ↦ ⟨fun P hP ↦ hp1 k hk P (by rwa [hp k hk hc]), ?_⟩
  change K.lane e1 k = _
  rw [he1 k hk, Array.val_to_slice, show (0#usize).val + k = k by simp, he k hk hc]

omit [Inhabited S] in
include K in
theorem ends_loop.spec (n : ℕ) (c : lanes.Chains) (count i : Std.Usize) (hc : count.val ≤ 8)
    (hi : i.val < 80) (x : Array (Array Std.U64 3#usize) 8#usize) (k : Std.Usize)
    (hn : k.val + n = min K.width count.val)
    (hx : ∀ l < k.val, x.val[l]! = c.values.val[80 * l + i.val]!) :
    lanes.ends_loop L c count i x k ⦃ r => ∀ l < min K.width count.val,
      r.val[l]! = c.values.val[80 * l + i.val]! ⦄ := by
  have h8 := K.width_le
  induction n generalizing x k with
  | zero =>
    rw [lanes.ends_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [show k.val = min K.width count.val by omega] at hx
    by_cases h1 : k < w
    · rw [ite_eq_left h1, ite_eq_right (by scalar_tac), WP.spec_ok]
      exact hx
    · rw [ite_eq_right h1, WP.spec_ok]
      exact hx
  | succ n ih =>
    have hV : wots.V.val = 80 := by simp [wots.V]
    rw [lanes.ends_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (UScalar.mul_spec (by rw [hV]; scalar_tac)) fun i2 hi2 ↦ ?_
    rw [hV] at hi2
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i3 hi3 ↦ ?_
    refine WP.spec_bind (index.spec c.values i3 (by simp; omega)) fun a ha ↦ ?_
    refine WP.spec_bind (update.spec x k a (by simp; omega)) fun x1 hx1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    exact ih x1 k1 (by omega) (fill (f := fun l a ↦ a = c.values.val[80 * l + i.val]!) hx1 hk1
      (by rw [ha, hi3, hi2]) hx)

include K in
theorem leaves_of_ends_loop.spec (n : ℕ) (c : lanes.Chains) (count : Std.Usize)
    (hc : count.val ≤ 8) (m : Array S 221#usize) (i : Std.Usize) (hn : i.val + n = 80) :
    lanes.leaves_of_ends_loop L c count m i ⦃ r => ∀ k < K.width, k < count.val →
      ∀ (P : Bytes) (e' : ℕ) (f : ℕ → Bytes), (∀ i < 80, Holds c.values.val[80 * k + i]! (f i)) →
        Filled K m k P e' ((List.range i.val).map f) →
        Filled K r k P e' ((List.range 80).map f) ⦄ := by
  induction n generalizing m i with
  | zero =>
    rw [lanes.leaves_of_ends_loop, ite_eq_right (by rw [Wots.lt_V]; omega), WP.spec_ok]
    intro k _ _ P e' f _ h
    rwa [show i.val = 80 by omega] at h
  | succ n ih =>
    have hi : i.val < 80 := by omega
    rw [lanes.leaves_of_ends_loop, ite_eq_left (Wots.lt_V.2 hi)]
    refine WP.spec_bind (UScalar.mul_spec (by simp only [hash.N]; scalar_tac)) fun i1 hi1 ↦ ?_
    have hi1 : i1.val = 20 * i.val := by simpa [hash.N] using hi1
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i2 hi2 ↦ ?_
    have hi2 : i2.val = 42 + 20 * i.val := by rw [hi2, hi1]; rfl
    refine WP.spec_bind (Pₘ := fun v ↦ ∀ k < K.width, k < count.val → ∀ x,
      Holds c.values.val[80 * k + i.val]! x → K.Holds v k x) ?_ fun v hv ↦ ?_
    · rw [lanes.ends]
      refine WP.spec_bind (ends_loop.spec K _ c count i hc hi _ 0#usize (by simp; rfl)
        fun l hl ↦ by simp at hl) fun x hx ↦ ?_
      exact WP.spec_mono (lanes_load.spec K x) fun r hr k hk hkc y hy ↦
        hr k hk y (by rwa [hx k (by omega)])
    refine WP.spec_bind (put.spec K m i.val hi i2 hi2 v) fun m1 hm1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i3 hi3 ↦ ?_
    have hi3 : i3.val = i.val + 1 := by simpa using hi3
    refine WP.spec_mono (ih m1 i3 (by omega)) fun r hr k hk hkc P e' f hf h ↦ ?_
    refine hr k hk hkc P e' f hf ?_
    rw [hi3, List.range_succ, List.map_append, List.map_singleton]
    exact hm1 k hk P e' _ _ (by simp) h (hv k hk hkc _ (hf _ hi))

include K in
/-- The leaf of a key, from the ends of its 80 chains. -/
theorem leaves_of_ends.spec (p : Array S 3#usize) (e : S) (c : lanes.Chains) (count : Std.Usize)
    (hc : count.val ≤ 8) :
    lanes.leaves_of_ends L p e c count ⦃ r => ∀ k < K.width, k < count.val →
      ∀ (P : Bytes) (e' : ℕ) (f : ℕ → Bytes), e' < 2 ^ 32 → K.Holds p k P → K.lane e k = field e' →
        (∀ i < 80, Holds c.values.val[80 * k + i]! (f i)) → K.Holds r k
          (run (Spec.th P (Spec.adrs Spec.WOTS_PK e') ((List.range 80).map f).flatten)) ⦄ := by
  rw [lanes.leaves_of_ends]
  refine WP.spec_bind (leaf_message.spec K p e) fun m hm ↦ ?_
  refine WP.spec_bind (leaves_of_ends_loop.spec K 80 c count hc m 0#usize (by simp))
    fun m1 hm1 ↦ ?_
  refine WP.spec_mono (hash_leaf.spec K m1) fun r hr k hk hkc P e' f he hp hle hf ↦ ?_
  exact hr k hk P e' _ (by simp) (hm1 k hk hkc P e' f hf (hm k hk P e' he hp hle))

end libxmss.Proofs
