import Libxmss.Proofs.Lanes.Digest
import Libxmss.Proofs.Lanes.Search.Counter
import Libxmss.Proofs.Lanes.Search.DigitSum
import Libxmss.Proofs.Wots

/-! # The search for a randomizer, several attempts at a time -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- Whether attempt `c` of the signer gives digits of sum 160. -/
def Accepted (P root : Bytes) (e : ℕ) (m : Bytes) (R0 c : ℕ) : Prop :=
  (run (Spec.digits P root e m (Spec.be Spec.N ((R0 + c) % 2 ^ (8 * Spec.N))))).sum = Spec.T

instance (P root : Bytes) (e : ℕ) (m : Bytes) (R0 c : ℕ) : Decidable (Accepted P root e m R0 c) :=
  inferInstanceAs (Decidable (_ = _))

/-- The randomizer `r + c`, as words and as bytes. -/
theorem Counter.plus.spec (r : Array Std.U8 20#usize) (c : Std.U64) :
    (do let n ← lanes.Counter.new r; lanes.Counter.plus n c) ⦃ w =>
      Holds w (Spec.be Spec.N ((Spec.toNat (bytes r.val) + c.val) % 2 ^ (8 * Spec.N))) ⦄ := by
  refine WP.spec_bind (Search.Counter.new.spec r) fun n hn ↦ ?_
  rw [← hn]
  exact Search.plus.spec n c

namespace Search

/-- The bytes of the randomizer of attempt `c`. -/
def attempt (R0 c : ℕ) : Bytes := Spec.be Spec.N ((R0 + c) % 2 ^ (8 * Spec.N))

/-- An attempt is accepted if the digits of its digest sum to 160. -/
theorem accepted_iff (P root : Bytes) (e : ℕ) (m : Bytes) (R0 c : ℕ) :
    Accepted P root e m R0 c ↔
      ((List.range 80).map (Wots.digit (digestOf P root e m (attempt R0 c)))).sum = 160 := by
  rw [Accepted, digits_eq]; rfl

omit [Inhabited S] in
include K in
theorem width_le : K.width ≤ 8 := Nat.le_of_dvd (by decide) K.width_dvd

omit [Inhabited S] in
include K in
theorem width_pos : 0 < K.width := Nat.pos_of_dvd_of_pos K.width_dvd (by decide)

omit [Inhabited S] in
include K in
/-- Entry `j` of the array, from entry `k` on, becomes the randomizer of attempt `c + j`. -/
theorem randomizers_loop.spec (n : ℕ) (r : lanes.Counter) (c : Std.U64)
    (x : Array (Array Std.U64 3#usize) 8#usize) (k : Std.Usize) (hc : c.val + 8 < 2 ^ 64)
    (hk : k.val + n = K.width)
    (hx : ∀ j < k.val, Holds x.val[j]! (attempt (counterNat r) (c.val + j))) :
    lanes.randomizers_loop L r c x k ⦃ x' =>
      ∀ j < K.width, Holds x'.val[j]! (attempt (counterNat r) (c.val + j)) ⦄ := by
  have hw := width_le K
  induction n generalizing x k with
  | zero =>
    rw [lanes.randomizers_loop]
    refine WP.spec_bind K.WIDTH fun w h ↦ ?_
    have hlt : ¬ k < w := by scalar_tac
    rw [ite_eq_right hlt, WP.spec_ok]
    exact fun j hj ↦ hx j (by omega)
  | succ n ih =>
    rw [lanes.randomizers_loop]
    refine WP.spec_bind K.WIDTH fun w h ↦ ?_
    have hlt : k < w := by scalar_tac
    have hcast : (UScalar.cast .U64 k).val = k.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    rw [ite_eq_left hlt]
    simp only [lift, bind_ok]
    refine WP.spec_bind (UScalar.add_spec (by rw [hcast]; scalar_tac)) fun i hi ↦ ?_
    rw [hcast] at hi
    refine WP.spec_bind (plus.spec r i) fun a ha ↦ ?_
    refine WP.spec_bind (Array.update_spec x k a (by simp; omega)) fun x1 hx1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    refine ih x1 k1 (by omega) fun j hj ↦ ?_
    have hl : j < x1.val.length := by simp; omega
    rw [getElem!_pos x1.val j hl]
    subst hx1
    simp only [Array.set_val_eq, List.getElem_set]
    split
    · next e => rw [← e, ← hi]; exact ha
    · next e =>
      have := hx j (by omega)
      rwa [getElem!_pos x.val j (by simp; omega)] at this

include K in
/-- Lane `j` holds the randomizer of attempt `c + j`. -/
theorem randomizers.spec (r : lanes.Counter) (c : Std.U64) (hc : c.val + 8 < 2 ^ 64) :
    lanes.randomizers L r c ⦃ v =>
      ∀ j < K.width, K.Holds v j (attempt (counterNat r) (c.val + j)) ⦄ := by
  rw [lanes.randomizers]
  refine WP.spec_bind (randomizers_loop.spec K K.width r c _ 0#usize hc (by simp)
    fun j hj ↦ by simp at hj) fun x hx ↦ ?_
  exact WP.spec_mono (lanes_load.spec K x) fun v hv j hj ↦ hv j hj _ (hx j hj)

include K in
/-- The first lane from `k` on whose digits sum to 160. -/
theorem first_codeword_loop.spec (d : Array S 3#usize) (h : ℕ → Bytes)
    (hd : ∀ j < K.width, K.Holds d j (h j)) (n : ℕ) (k : Std.Usize) (hk : k.val + n = K.width) :
    lanes.first_codeword_loop L d k ⦃ r => k.val ≤ r.val ∧ r.val ≤ K.width ∧
      (∀ j, k.val ≤ j → j < r.val → ((List.range 80).map (Wots.digit (h j))).sum ≠ 160) ∧
      (r.val < K.width → ((List.range 80).map (Wots.digit (h r.val))).sum = 160) ⦄ := by
  have hw := width_le K
  induction n generalizing k with
  | zero =>
    rw [lanes.first_codeword_loop]
    refine WP.spec_bind K.WIDTH fun w h ↦ ?_
    have hlt : ¬ k < w := by scalar_tac
    rw [ite_eq_right hlt, WP.spec_ok]
    exact ⟨le_rfl, by omega, fun j _ _ ↦ by omega, fun _ ↦ by omega⟩
  | succ n ih =>
    rw [lanes.first_codeword_loop]
    refine WP.spec_bind K.WIDTH fun w hwd ↦ ?_
    have hlt : k < w := by scalar_tac
    rw [ite_eq_left hlt]
    refine WP.spec_bind (lanes_lane.spec K d k _ (by omega) (hd k.val (by omega))) fun a ha ↦ ?_
    refine WP.spec_bind (digit_sum.spec a _ ha) fun s hs ↦ ?_
    by_cases h160 : s.val = 160
    · have hb : ¬ (s != 160#u64) = true := by simp; scalar_tac
      rw [ite_eq_right hb, WP.spec_ok]
      exact ⟨le_rfl, by omega, fun j _ _ ↦ by omega, fun _ ↦ by rw [← hs, h160]⟩
    · have hb : (s != 160#u64) = true := by simp; scalar_tac
      rw [ite_eq_left hb]
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
      have hk1 : k1.val = k.val + 1 := by simpa using hk1
      refine WP.spec_mono (ih k1 (by omega)) fun r hr ↦ ?_
      refine ⟨by omega, hr.2.1, fun j h1 h2 ↦ ?_, hr.2.2.2⟩
      by_cases hj : j = k.val
      · subst hj; rw [← hs]; exact h160
      · exact hr.2.2.1 j (by omega) h2

include K in
/-- The first lane whose attempt is accepted. -/
theorem first_accepted.spec (P root m : Bytes) (e R0 c : ℕ) (d : Array S 3#usize)
    (hd : ∀ j < K.width, K.Holds d j (digestOf P root e m (attempt R0 (c + j)))) :
    lanes.first_codeword L d ⦃ r => r.val ≤ K.width ∧
      (∀ j < r.val, ¬ Accepted P root e m R0 (c + j)) ∧
      (r.val < K.width → Accepted P root e m R0 (c + r.val)) ⦄ := by
  refine WP.spec_mono (first_codeword_loop.spec K d _ hd K.width 0#usize (by simp)) fun r hr ↦ ?_
  exact ⟨hr.2.1, fun j hj h ↦ hr.2.2.1 j (by simp) hj ((accepted_iff ..).1 h),
    fun h ↦ (accepted_iff ..).2 (hr.2.2.2 h)⟩

/-- From word `i` on, the loop puts each word of the block in every lane. -/
theorem splat_block_loop.spec (block : Array Std.U64 17#usize) (n : ℕ) (out : Array S 17#usize)
    (i : Std.Usize) (hi : i.val + n = 17)
    (ho : ∀ j < i.val, ∀ k < K.width, K.lane out.val[j]! k = word block.val[j]!) :
    lanes.splat_block_loop L block out i ⦃ r =>
      ∀ j < 17, ∀ k < K.width, K.lane r.val[j]! k = word block.val[j]! ⦄ := by
  induction n generalizing out i with
  | zero =>
    have hlt : ¬ i < 17#usize := by scalar_tac
    rw [lanes.splat_block_loop, ite_eq_right hlt, WP.spec_ok]
    exact fun j hj ↦ ho j (by omega)
  | succ n ih =>
    have hlt : i < 17#usize := by scalar_tac
    rw [lanes.splat_block_loop, ite_eq_left hlt]
    refine WP.spec_bind (Array.index_usize_spec block i (by simp; omega)) fun b hb ↦ ?_
    refine WP.spec_bind (K.splat b) fun t ht ↦ ?_
    refine WP.spec_bind (Array.update_spec out i t (by simp; omega)) fun o1 ho1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
    have hi1 : i1.val = i.val + 1 := by simpa using hi1
    refine ih o1 i1 (by omega) fun j hj k hk ↦ ?_
    rw [getElem!_pos o1.val j (by simp; omega)]
    subst ho1
    simp only [Array.set_val_eq, List.getElem_set]
    split
    · next e => subst e; rw [ht k hk, hb, getElem!_pos block.val _ (by simp; omega)]
    · next e =>
      have := ho j (by omega) k hk
      rwa [getElem!_pos out.val _ (by simp; omega)] at this

include K in
/-- `splat_block` puts each word of the block in every lane. -/
theorem splat_block.spec (block : Array Std.U64 17#usize) :
    lanes.splat_block L block ⦃ r =>
      ∀ j < 17, ∀ k < K.width, K.lane r.val[j]! k = word block.val[j]! ⦄ := by
  rw [lanes.splat_block]
  refine WP.spec_bind (K.splat 0#u64) fun t _ ↦ ?_
  exact splat_block_loop.spec K block 17 _ 0#usize (by simp) fun j hj ↦ by simp at hj

include K in
/-- With at most `n` attempts left, the loop returns the least accepted attempt from `c` on, or a
number from `to` on if there is none before it. -/
theorem search_loop.spec (P root m : Bytes) (e : ℕ) (r : lanes.Counter) («to» : Std.U64)
    (hto : «to».val ≤ 2 ^ 33) (block : Array S 17#usize)
    (hb : ∀ k < K.width, BlockHolds (fun i ↦ K.lane block.val[i]! k) P root e m) (n : ℕ)
    (c : Std.U64) (found : Bool) (hn : «to».val ≤ c.val + n)
    (hf : found = true → Accepted P root e m (counterNat r) c.val) :
    lanes.search_loop L r «to» block c found ⦃ c' => c.val ≤ c'.val ∧
      (∀ i, c.val ≤ i → i < c'.val → ¬ Accepted P root e m (counterNat r) i) ∧
      (c'.val < «to».val → Accepted P root e m (counterNat r) c'.val) ⦄ := by
  have hw := width_le K
  have hw0 := width_pos K
  induction n generalizing c found with
  | zero =>
    rw [lanes.search_loop]
    have hlt : ¬ c < «to» := by scalar_tac
    by_cases h : found = true
    · rw [ite_eq_left h, WP.spec_ok]
      exact ⟨le_rfl, fun i _ _ ↦ by omega, fun _ ↦ hf h⟩
    · rw [ite_eq_right h, ite_eq_right hlt, WP.spec_ok]
      exact ⟨le_rfl, fun i _ _ ↦ by omega, fun _ ↦ by omega⟩
  | succ n ih =>
    rw [lanes.search_loop]
    by_cases h : found = true
    · rw [ite_eq_left h, WP.spec_ok]
      exact ⟨le_rfl, fun i _ _ ↦ by omega, fun _ ↦ hf h⟩
    rw [ite_eq_right h]
    by_cases hlt : c < «to»
    · rw [ite_eq_left hlt]
      have hlt' : c.val < «to».val := by scalar_tac
      refine WP.spec_bind (randomizers.spec K r c (by omega)) fun a ha ↦ ?_
      refine WP.spec_bind (digest.spec K block a) fun d hd ↦ ?_
      have hd' : ∀ j < K.width, K.Holds d j
          (digestOf P root e m (attempt (counterNat r) (c.val + j))) :=
        fun j hj ↦ hd j hj P root m _ e (hb j hj) (ha j hj)
      refine WP.spec_bind (first_accepted.spec K P root m e _ _ d hd') fun k hk ↦ ?_
      obtain ⟨hk1, hk2, hk3⟩ := hk
      refine WP.spec_bind K.WIDTH fun w hwd ↦ ?_
      have hcast : (UScalar.cast .U64 k).val = k.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      simp only [lift, bind_ok]
      refine WP.spec_bind (UScalar.add_spec (by rw [hcast]; scalar_tac)) fun c1 hc1 ↦ ?_
      rw [hcast] at hc1
      have below : ∀ i, c.val ≤ i → i < c1.val → ¬ Accepted P root e m (counterNat r) i := by
        intro i h1 h2
        have := hk2 (i - c.val) (by omega)
        rwa [show c.val + (i - c.val) = i by omega] at this
      by_cases hkw : k < w
      · rw [decide_eq_true hkw, lanes.search_loop, ite_eq_left rfl, WP.spec_ok]
        refine ⟨by omega, below, fun _ ↦ ?_⟩
        rw [hc1]
        exact hk3 (by scalar_tac)
      · have hkw' : k.val = K.width := by scalar_tac
        refine WP.spec_mono (ih c1 _ (by omega) fun h ↦ absurd (of_decide_eq_true h) hkw)
          fun c' hc' ↦ ⟨by omega, fun i h1 h2 ↦ ?_, hc'.2.2⟩
        by_cases hi : i < c1.val
        · exact below i h1 hi
        · exact hc'.2.1 i (by omega) h2
    · rw [ite_eq_right hlt, WP.spec_ok]
      have hlt' : ¬ c.val < «to».val := by scalar_tac
      exact ⟨le_rfl, fun i _ _ ↦ by omega, fun _ ↦ by omega⟩

end Search

include K in
/-- `search` returns the least accepted attempt of its range, and `to` if there is none. -/
theorem search.spec (p root : Array Std.U8 20#usize) (e : Std.U32) (m : Array Std.U8 40#usize)
    (r : Array Std.U8 20#usize) («from» «to» : Std.U64) (hle : «from».val ≤ «to».val)
    (hto : «to».val ≤ 2 ^ 33) :
    (do let block ← lanes.digest_block p root m e
        let n ← lanes.Counter.new r
        lanes.search L block n «from» «to») ⦃ c =>
      let A := Accepted (bytes p.val) (bytes root.val) e.val (bytes m.val) (Spec.toNat (bytes r.val))
      «from».val ≤ c.val ∧ c.val ≤ «to».val ∧ (∀ i, «from».val ≤ i → i < c.val → ¬ A i) ∧
        (c.val < «to».val → A c.val) ⦄ := by
  refine WP.spec_bind (digest_block.spec p root m e) fun b hb ↦ ?_
  refine WP.spec_bind (Search.Counter.new.spec r) fun n hn ↦ ?_
  rw [← hn, lanes.search]
  refine WP.spec_bind (Search.splat_block.spec K b) fun block hblock ↦ ?_
  have hB : ∀ k < K.width, BlockHolds (fun i ↦ K.lane block.val[i]! k) (bytes p.val)
      (bytes root.val) e.val (bytes m.val) := by
    intro k hk
    refine ⟨hb.1, hb.2.1, hb.2.2.1, (List.flatMap_congr fun i hi ↦ ?_).trans hb.2.2.2⟩
    have hi : i < 15 := List.mem_range.1 hi
    simp only [hblock (i + 2) (by omega) k hk]
  refine WP.spec_bind (Search.search_loop.spec K _ _ _ _ n «to» hto block hB «to».val «from» false
    (by omega) (by simp)) fun c hc ↦ ?_
  by_cases hlt : c < «to»
  · have hlt' : c.val < «to».val := by scalar_tac
    rw [ite_eq_left hlt, WP.spec_ok]
    exact ⟨hc.1, by omega, hc.2.1, hc.2.2⟩
  · have hlt' : ¬ c.val < «to».val := by scalar_tac
    rw [ite_eq_right hlt, WP.spec_ok]
    exact ⟨hle, le_rfl, fun i h1 h2 ↦ hc.2.1 i h1 (by omega), fun h ↦ by omega⟩

/-- The specification's search finds the least accepted attempt. -/
theorem randomizer_eq (P root : Bytes) (e : ℕ) (m : Bytes) (R0 n c : ℕ)
    (h : ∀ i < c, ¬ Accepted P root e m R0 i) (hc : c ≤ n) :
    run (Spec.randomizer P root e m R0 n 0) =
      if c = n then none
      else if Accepted P root e m R0 c then
        let R := Spec.be Spec.N ((R0 + c) % 2 ^ (8 * Spec.N))
        some (R, run (Spec.digits P root e m R))
      else run (Spec.randomizer P root e m R0 (n - c) c) := by
  have key : ∀ c, c ≤ n → (∀ i < c, ¬ Accepted P root e m R0 i) →
      run (Spec.randomizer P root e m R0 n 0) =
        run (Spec.randomizer P root e m R0 (n - c) c) := by
    intro c
    induction c with
    | zero => intro _ _; rfl
    | succ c ih =>
      intro hc h
      have ha : ¬ (run (Spec.digits P root e m
          (Spec.be Spec.N ((R0 + c) % 2 ^ (8 * Spec.N))))).sum = Spec.T := h c (by omega)
      rw [ih (by omega) fun i hi ↦ h i (by omega), show n - c = (n - (c + 1)) + 1 by omega,
        Spec.randomizer]
      simp only [run_bind]
      rw [ite_eq_right ha]
  rw [key c hc h]
  split
  · next hn => rw [hn, Nat.sub_self, Spec.randomizer, run_pure]
  split
  · next hn ha =>
    have ha : (run (Spec.digits P root e m
        (Spec.be Spec.N ((R0 + c) % 2 ^ (8 * Spec.N))))).sum = Spec.T := ha
    rw [show n - c = (n - c - 1) + 1 by omega, Spec.randomizer]
    simp only [run_bind]
    rw [ite_eq_left ha, run_pure]
  · rfl


end libxmss.Proofs
