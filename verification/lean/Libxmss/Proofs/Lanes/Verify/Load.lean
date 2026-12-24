import Libxmss.Proofs.Lanes.Verify.Claim

/-! # The claims, loaded into the lanes, and the digests of their messages

The lanes beyond the claims repeat claim 0. Nothing is said about them. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- Writing entry `k` extends what is known of the entries below `k`. -/
theorem fill {α : Type} [Inhabited α] {x x' : List α} {f : ℕ → α → Prop} {k k1 : ℕ} {a : α}
    (hx : ∀ i, x'[i]! = if i = k then a else x[i]!) (hk : k1 = k + 1) (ha : f k a)
    (h : ∀ i < k, f i x[i]!) : ∀ i < k1, f i x'[i]! := by
  intro i hi
  rw [hx]
  by_cases hik : i = k
  · rw [ite_eq_left hik, hik]; exact ha
  · rw [ite_eq_right hik]; exact h i (by omega)

/-- Reading a slice. -/
theorem slice_index.spec {α : Type} [Inhabited α] (a : Slice α) (i : Std.Usize)
    (h : i.val < a.length) : Slice.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ := by
  have hl : i.val < a.val.length := h
  refine WP.spec_mono (Slice.index_usize_spec a i h) fun x hx ↦ ?_
  rw [hx, getElem!_pos a.val i.val hl]

theorem claim_of.spec (claims : Slice lanes.Claim) (k : Std.Usize) (h : 0 < claims.length) :
    lanes.claim_of claims k ⦃ c => k.val < claims.length → c = claims.val[k.val]! ⦄ := by
  rw [lanes.claim_of]
  by_cases hk : k < claims.len
  · simp only [hk, ite_true]
    exact WP.spec_mono (slice_index.spec claims k (by scalar_tac)) fun c hc _ ↦ hc
  · simp only [hk, ite_false]
    exact WP.spec_mono (slice_index.spec claims 0#usize (by simpa using h))
      fun c _ hk' ↦ absurd hk' (by scalar_tac)

omit [Inhabited S] in
include K in
theorem block_word_loop.spec (n : ℕ) (claims : Slice lanes.Claim) (h : 0 < claims.length)
    (i : Std.Usize) (hi : i.val < 17) (x : Array Std.U64 8#usize) (k : Std.Usize)
    (hn : k.val + n = K.width)
    (hx : ∀ l < k.val, l < claims.length → x.val[l]! = (claims.val[l]!).block.val[i.val]!) :
    lanes.block_word_loop L claims i x k ⦃ r => ∀ l < K.width, l < claims.length →
      r.val[l]! = (claims.val[l]!).block.val[i.val]! ⦄ := by
  have h8 := K.width_le
  induction n generalizing x k with
  | zero =>
    rw [lanes.block_word_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    rwa [show k.val = K.width by omega] at hx
  | succ n ih =>
    rw [lanes.block_word_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (claim_of.spec claims k h) fun c hc ↦ ?_
    refine WP.spec_bind (index.spec c.block i (by simpa using hi)) fun y hy ↦ ?_
    refine WP.spec_bind (update.spec x k y (by simp; omega)) fun x1 hx1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    exact ih x1 k1 (by omega) (fill
      (f := fun l a ↦ l < claims.length → a = (claims.val[l]!).block.val[i.val]!) hx1 hk1
      (fun hl ↦ by rw [hy, hc hl]) hx)

omit [Inhabited S] in
include K in
theorem block_word.spec (claims : Slice lanes.Claim) (h : 0 < claims.length) (i : Std.Usize)
    (hi : i.val < 17) : lanes.block_word L claims i ⦃ r => ∀ l < K.width, l < claims.length →
      K.lane r l = word (claims.val[l]!).block.val[i.val]! ⦄ := by
  have h8 := K.width_le
  rw [lanes.block_word]
  refine WP.spec_bind (block_word_loop.spec K _ claims h i hi _ 0#usize (by simp; rfl)
    fun l hl ↦ by simp at hl) fun x hx ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_mono (K.load _ 0#usize (by simp; omega)) fun r hr l hl hc ↦ ?_
  rw [hr l hl, Array.val_to_slice, show (0#usize).val + l = l by simp, hx l hl hc]

include K in
theorem digests_loop0.spec (n : ℕ) (claims : Slice lanes.Claim) (h : 0 < claims.length)
    (b : Array S 17#usize) (i : Std.Usize) (h2 : 2 ≤ i.val) (hn : i.val + n = 17)
    (hb : ∀ j < i.val, 2 ≤ j → ∀ l < K.width, l < claims.length →
      K.lane b.val[j]! l = word (claims.val[l]!).block.val[j]!) :
    lanes.digests_loop0 L claims b i ⦃ r => ∀ j < 17, 2 ≤ j → ∀ l < K.width, l < claims.length →
      K.lane r.val[j]! l = word (claims.val[l]!).block.val[j]! ⦄ := by
  induction n generalizing b i with
  | zero =>
    rw [lanes.digests_loop0, ite_eq_right (by scalar_tac), WP.spec_ok]
    rwa [show i.val = 17 by omega] at hb
  | succ n ih =>
    rw [lanes.digests_loop0, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (block_word.spec K claims h i (by omega)) fun t ht ↦ ?_
    refine WP.spec_bind (update.spec b i t (by simp; omega)) fun b1 hb1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
    have hi1 : i1.val = i.val + 1 := by simpa using hi1
    exact ih b1 i1 (by omega) (by omega) (fill (f := fun j a ↦ 2 ≤ j → ∀ l < K.width,
      l < claims.length → K.lane a l = word (claims.val[l]!).block.val[j]!) hb1 hi1
      (fun _ ↦ ht) hb)

omit [Inhabited S] in
include K in
theorem digests_loop1.spec (n : ℕ) (claims : Slice lanes.Claim) (h : 0 < claims.length)
    (x : Array (Array Std.U64 3#usize) 8#usize) (k : Std.Usize) (hn : k.val + n = K.width)
    (hx : ∀ l < k.val, l < claims.length → x.val[l]! = (claims.val[l]!).randomizer) :
    lanes.digests_loop1 L claims x k ⦃ r => ∀ l < K.width, l < claims.length →
      r.val[l]! = (claims.val[l]!).randomizer ⦄ := by
  have h8 := K.width_le
  induction n generalizing x k with
  | zero =>
    rw [lanes.digests_loop1]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    rwa [show k.val = K.width by omega] at hx
  | succ n ih =>
    rw [lanes.digests_loop1]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (claim_of.spec claims k h) fun c hc ↦ ?_
    refine WP.spec_bind (update.spec x k _ (by simp; omega)) fun x1 hx1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    exact ih x1 k1 (by omega) (fill
      (f := fun l a ↦ l < claims.length → a = (claims.val[l]!).randomizer) hx1 hk1
      (fun hl ↦ by rw [hc hl]) hx)

omit [Inhabited S] in
include K in
theorem low_half.bound (x : S) :
    lanes.low_half L x ⦃ r => ∀ k < K.width, (K.lane r k).toNat < 2 ^ 32 ⦄ := by
  rw [lanes.low_half]
  refine WP.spec_bind (K.shl x 32#u32 (by simp)) fun t _ ↦ ?_
  refine WP.spec_mono (K.shr t 32#u32 (by simp)) fun r hr k hk ↦ ?_
  rw [hr k hk]
  have h := (K.lane t k).toNat_lt
  generalize K.lane t k = y at h ⊢
  have e : (y >>> (32#u32).val.toUInt64).toNat = y.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  omega

include K in
/-- A hash is a hash value in every lane, whatever the state. -/
theorem hash_any.spec (a : Array S 25#usize) :
    lanes.hash L a ⦃ r => ∀ k < K.width, ∃ h, K.Holds r k h ⦄ := by
  rw [lanes.hash]
  refine WP.spec_bind (permute_first.spec K a) fun a1 _ ↦ ?_
  refine WP.spec_bind (index.spec a1 0#usize (by simp)) fun x _ ↦ ?_
  refine WP.spec_bind (index.spec a1 1#usize (by simp)) fun y _ ↦ ?_
  refine WP.spec_bind (index.spec a1 2#usize (by simp)) fun z _ ↦ ?_
  refine WP.spec_bind (low_half.bound K z) fun t ht ↦ ?_
  rw [WP.spec_ok]
  exact fun k hk ↦ ⟨_, rfl, by simpa using ht k hk⟩

include K in
theorem digest_any.spec (block : Array S 17#usize) (r : Array S 3#usize) :
    lanes.digest L block r ⦃ d => ∀ k < K.width, ∃ h, K.Holds d k h ⦄ := by
  rw [lanes.digest]
  refine WP.spec_bind (K.splat 0#u64) fun t _ ↦ ?_
  refine WP.spec_bind (index.spec _ _ (by simp)) fun _ _ ↦ ?_
  refine WP.spec_bind (update.spec _ _ _ (by simp)) fun _ _ ↦ ?_
  refine WP.spec_bind (index.spec _ _ (by simp)) fun _ _ ↦ ?_
  refine WP.spec_bind (update.spec _ _ _ (by simp)) fun _ _ ↦ ?_
  refine WP.spec_bind (index.spec _ _ (by simp)) fun _ _ ↦ ?_
  refine WP.spec_bind (index.spec _ _ (by simp)) fun _ _ ↦ ?_
  refine WP.spec_bind (K.xor _ _) fun _ _ ↦ ?_
  refine WP.spec_bind (update.spec _ _ _ (by simp)) fun _ _ ↦ ?_
  iterate 14
    refine WP.spec_bind (index.spec _ _ (by simp)) fun _ _ ↦ ?_
    refine WP.spec_bind (update.spec _ _ _ (by simp)) fun _ _ ↦ ?_
  exact hash_any.spec K _

/-- A block depends on its words 2 to 16. -/
theorem BlockHolds.congr {w w' : ℕ → UInt64} {P root m : Bytes} {e : ℕ}
    (h : BlockHolds w P root e m) (hw : ∀ i < 17, 2 ≤ i → w' i = w i) :
    BlockHolds w' P root e m := by
  refine ⟨h.1, h.2.1, h.2.2.1, Eq.trans ?_ h.2.2.2⟩
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hi := List.mem_range.1 hi
  rw [hw _ (by omega) (by omega)]

include K in
/-- Every lane of `digests` holds a value: the digest of its claim's message, if it has a claim. -/
theorem digests.spec (claims : Slice lanes.Claim) (h : 0 < claims.length) :
    lanes.digests L claims ⦃ d => ∀ k < K.width, ∃ x, K.Holds d k x ∧ (k < claims.length →
      ∀ pk m sig, Claims claims.val[k]! pk m sig → x = digestOf (pk.take 20) (pk.drop 20)
        (Spec.toNat (sig.take 4)) m ((sig.drop 4).take 20)) ⦄ := by
  rw [lanes.digests]
  refine WP.spec_bind (K.splat 0#u64) fun t _ ↦ ?_
  refine WP.spec_bind (digests_loop0.spec K 15 claims h _ 2#usize (by simp) (by simp)
    fun j hj h2 ↦ by simp at hj; omega) fun b hb ↦ ?_
  refine WP.spec_bind (digests_loop1.spec K _ claims h _ 0#usize (by simp; rfl)
    fun l hl ↦ by simp at hl) fun x hx ↦ ?_
  refine WP.spec_bind (lanes_load.spec K x) fun r hr ↦ ?_
  obtain ⟨d, hd, h1⟩ := exists_ok (digest_any.spec K b r)
  obtain ⟨d', hd', h2⟩ := exists_ok (digest.spec K b r)
  obtain rfl : d = d' := by rw [hd] at hd'; simpa using hd'
  rw [hd, WP.spec_ok]
  intro k hk
  obtain ⟨y, hy⟩ := h1 k hk
  refine ⟨y, hy, fun hkc pk m sig hc ↦ ?_⟩
  have h3 := h2 k hk _ _ _ _ _ (hc.block.congr fun i hi h2 ↦ hb i hi h2 k hk hkc)
    (hr k hk _ (by rw [hx k hk hkc]; exact hc.randomizer))
  rw [hy.1, ← hc.e, ← h3.1]

end libxmss.Proofs
