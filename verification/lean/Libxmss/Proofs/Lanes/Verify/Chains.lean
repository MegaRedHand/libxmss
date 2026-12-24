import Libxmss.Proofs.Lanes.Search.DigitSum
import Libxmss.Proofs.Lanes.Verify.Load

/-! # The first and the last loop of `verify` -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- The engine and the scalar code extract the digits with the same loop. -/
theorem digits_of_loop_eq : lanes.digits_of_loop = wots.digits_loop := by
  delta lanes.digits_of_loop wots.digits_loop
  rfl

theorem digits_of.spec (w : Array Std.U64 3#usize) (h : Bytes) (hw : Holds w h) :
    lanes.digits_of w ⦃ r => ∀ i < 80, r.val[i]!.val = Wots.digit h i ⦄ := by
  rw [lanes.digits_of, digits_of_loop_eq]
  refine WP.spec_bind (hash_of.spec w h hw) fun d hd ↦ ?_
  refine WP.spec_mono (Wots.digits_loop.spec 80 d _ 0#usize (by simp)) fun r hr i hi ↦ ?_
  have := hr i hi
  rw [ite_eq_right (by simp), Wots.digitList_getD _ _ hi, hd] at this
  rw [getElem!_pos r.val i (by simpa using hi), this]

/-- `put_chains` writes chains `80 k` to `80 k + 79`. -/
theorem put_chains_loop.spec (n : ℕ) (c : lanes.Chains) (k : Std.Usize) (hk : k.val < 8)
    (claim : lanes.Claim) (x : Array Std.U8 80#usize) (i : Std.Usize) (hn : i.val + n = 80) :
    lanes.put_chains_loop c k claim x i ⦃ c' => c'.«to» = c.«to» ∧
      (∀ l, i.val ≤ l → l < 80 → c'.values.val[80 * k.val + l]! = claim.values.val[l]! ∧
        c'.«from».val[80 * k.val + l]! = x.val[l]!) ∧
      ∀ l, l < 80 * k.val + i.val ∨ 80 * k.val + 80 ≤ l →
        c'.values.val[l]! = c.values.val[l]! ∧ c'.«from».val[l]! = c.«from».val[l]! ⦄ := by
  induction n generalizing c i with
  | zero =>
    rw [lanes.put_chains_loop, ite_eq_right (by rw [Wots.lt_V]; omega), WP.spec_ok]
    exact ⟨rfl, fun l _ _ ↦ by omega, fun l _ ↦ ⟨rfl, rfl⟩⟩
  | succ n ih =>
    have hi : i.val < 80 := by omega
    have hV : wots.V.val = 80 := by simp [wots.V]
    rw [lanes.put_chains_loop, ite_eq_left (Wots.lt_V.2 hi)]
    refine WP.spec_bind (index.spec claim.values i (by simpa using hi)) fun a ha ↦ ?_
    refine WP.spec_bind (UScalar.mul_spec (by rw [hV]; scalar_tac)) fun i1 hi1 ↦ ?_
    rw [hV] at hi1
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i2 hi2 ↦ ?_
    refine WP.spec_bind (update.spec c.values i2 a (by simp; omega)) fun a1 ha1 ↦ ?_
    refine WP.spec_bind (index.spec x i (by simpa using hi)) fun y hy ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i4 hi4 ↦ ?_
    refine WP.spec_bind (update.spec c.«from» i4 y (by simp; omega)) fun a2 ha2 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i5 hi5 ↦ ?_
    have hi5 : i5.val = i.val + 1 := by simpa using hi5
    refine WP.spec_mono (ih { c with values := a1, «from» := a2 } i5 (by omega)) fun c' hc' ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hc'
    refine ⟨h1, fun l hl hl' ↦ ?_, fun l hl ↦ ?_⟩
    · by_cases hli : l = i.val
      · subst hli
        obtain ⟨e1, e2⟩ := h3 (80 * k.val + i.val) (by omega)
        rw [e1, e2, ha1, ha2, ite_eq_left (by omega), ite_eq_left (by omega)]
        exact ⟨ha, hy⟩
      · exact h2 l (by omega) hl'
    · obtain ⟨e1, e2⟩ := h3 l (by omega)
      rw [e1, e2, ha1, ha2, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ⟨rfl, rfl⟩

/-- The sum of the digits of a digest. -/
def digitSum (h : Bytes) : ℕ := ((List.range 80).map (Wots.digit h)).sum

/-- Claim `k`, whose digest is `h`, is ready for `advance`. -/
structure Ready (claim : lanes.Claim) (h : Bytes) (keys : Array lanes.Key 8#usize)
    (valid : Array Bool 8#usize) (c : lanes.Chains) (k : ℕ) : Prop where
  key : keys.val[k]! = claim.key
  valid : valid.val[k]! = decide (digitSum h = 160)
  chains : digitSum h = 160 → ∀ i < 80, c.values.val[80 * k + i]! = claim.values.val[i]! ∧
    c.«from».val[80 * k + i]!.val = Wots.digit h i

include K in
theorem verify_loop0.spec (n : ℕ) (claims : Slice lanes.Claim) (count : Std.Usize)
    (hc : count.val = claims.length) (hw : claims.length ≤ K.width) (digest : Array S 3#usize)
    (h : ℕ → Bytes) (hd : ∀ k < claims.length, K.Holds digest k (h k))
    (keys : Array lanes.Key 8#usize) (valid : Array Bool 8#usize) (c : lanes.Chains)
    (k : Std.Usize) (hk : k.val + n = claims.length)
    (hr : ∀ l < k.val, Ready claims.val[l]! (h l) keys valid c l)
    (hf : ∀ l, k.val ≤ l → l < 8 → valid.val[l]! = false) :
    lanes.verify_loop0 L claims count digest keys valid c k ⦃ r => r.2.2.«to» = c.«to» ∧
      ∀ l < claims.length, Ready claims.val[l]! (h l) r.1 r.2.1 r.2.2 l ⦄ := by
  have h8 := K.width_le
  induction n generalizing keys valid c k with
  | zero =>
    rw [lanes.verify_loop0, ite_eq_right (by scalar_tac), WP.spec_ok]
    rw [show k.val = claims.length by omega] at hr
    exact ⟨rfl, hr⟩
  | succ n ih =>
    have hkc : k.val < claims.length := by omega
    rw [lanes.verify_loop0, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (lanes_lane.spec K digest k _ (by omega) (hd _ hkc)) fun w hw' ↦ ?_
    refine WP.spec_bind (slice_index.spec claims k hkc) fun c1 hc1 ↦ ?_
    refine WP.spec_bind (update.spec keys k c1.key (by simp; omega)) fun keys1 hk1 ↦ ?_
    refine WP.spec_bind (Search.digit_sum.spec w _ hw') fun s hs ↦ ?_
    have hs : s.val = digitSum (h k.val) := hs
    refine WP.spec_bind (Pₘ := fun r : Array Bool 8#usize × lanes.Chains ↦ r.2.«to» = c.«to» ∧
      (∀ l, k.val < l → l < 8 → r.1.val[l]! = false) ∧
      ∀ l < k.val + 1, Ready claims.val[l]! (h l) keys1 r.1 r.2 l) ?_ ?_
    · by_cases h160 : s = 160#u64
      · have h160' : digitSum (h k.val) = 160 := by rw [← hs, h160]; rfl
        rw [ite_eq_left h160]
        refine WP.spec_bind (update.spec valid k true (by simp; omega)) fun v1 hv1 ↦ ?_
        refine WP.spec_bind (digits_of.spec w _ hw') fun x hx ↦ ?_
        refine WP.spec_bind (put_chains_loop.spec 80 c k (by omega) c1 x 0#usize (by simp))
          fun c2 hc2 ↦ ?_
        obtain ⟨h1, h2, h3⟩ := hc2
        rw [WP.spec_ok]
        refine ⟨h1, fun l hl hl' ↦ ?_, fun l hl ↦ ?_⟩
        · change v1.val[l]! = false
          rw [hv1, ite_eq_right (by omega)]
          exact hf l (by omega) hl'
        · by_cases hlk : l = k.val
          · subst hlk
            refine ⟨by rw [hk1, ite_eq_left rfl, hc1], ?_, fun _ i hi ↦ ?_⟩
            · rw [hv1, ite_eq_left rfl, decide_eq_true h160']
            · obtain ⟨e1, e2⟩ := h2 i (by simp) hi
              exact ⟨by rw [← hc1]; exact e1, by rw [e2]; exact hx i hi⟩
          · have r := hr l (by omega)
            refine ⟨by rw [hk1, ite_eq_right hlk, r.key], ?_, fun hs i hi ↦ ?_⟩
            · rw [hv1, ite_eq_right hlk, r.valid]
            · obtain ⟨e1, e2⟩ := h3 (80 * l + i) (by omega)
              rw [e1, e2]
              exact r.chains hs i hi
      · have h160' : digitSum (h k.val) ≠ 160 := by rw [← hs]; scalar_tac
        rw [ite_eq_right h160, WP.spec_ok]
        refine ⟨rfl, fun l hl hl' ↦ hf l (by omega) hl', fun l hl ↦ ?_⟩
        by_cases hlk : l = k.val
        · subst hlk
          refine ⟨by rw [hk1, ite_eq_left rfl, hc1], ?_, fun h ↦ absurd h h160'⟩
          rw [hf _ le_rfl (by omega), decide_eq_false h160']
        · have r := hr l (by omega)
          exact ⟨by rw [hk1, ite_eq_right hlk, r.key], r.valid, r.chains⟩
    · rintro ⟨v1, c2⟩ ⟨h1, h2, h3⟩
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1' ↦ ?_
      have hk1' : k1.val = k.val + 1 := by simpa using hk1'
      refine WP.spec_mono (ih keys1 v1 c2 k1 (by omega) (by rwa [hk1'])
        fun l hl hl' ↦ h2 l (by omega) hl') fun r hr ↦ ⟨hr.1.trans h1, hr.2⟩

/-- `same` compares three words. -/
theorem same.spec (a b : Array Std.U64 3#usize) : lanes.same a b ⦃ r => r = decide (a = b) ⦄ := by
  have hx : a = b ↔ a.val[0]! = b.val[0]! ∧ a.val[1]! = b.val[1]! ∧ a.val[2]! = b.val[2]! := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h0, h1, h2⟩
      have hl : a.val.length = b.val.length := a.property.trans b.property.symm
      refine (Array.eq_iff a b).2 (List.ext_getElem hl fun i i1 i2 ↦ ?_)
      rw [← getElem!_pos a.val i i1, ← getElem!_pos b.val i i2]
      have hi : i < 3 := by simpa using i1
      interval_cases i <;> assumption
  rw [lanes.same]
  refine WP.spec_bind (index.spec a 0#usize (by simp)) fun a0 h0 ↦ ?_
  refine WP.spec_bind (index.spec b 0#usize (by simp)) fun b0 h0' ↦ ?_
  have h0 : a0 = a.val[0]! := h0
  have h0' : b0 = b.val[0]! := h0'
  by_cases e0 : a0 = b0
  · rw [ite_eq_left e0]
    refine WP.spec_bind (index.spec a 1#usize (by simp)) fun a1 h1 ↦ ?_
    refine WP.spec_bind (index.spec b 1#usize (by simp)) fun b1 h1' ↦ ?_
    have h1 : a1 = a.val[1]! := h1
    have h1' : b1 = b.val[1]! := h1'
    by_cases e1 : a1 = b1
    · rw [ite_eq_left e1]
      refine WP.spec_bind (index.spec a 2#usize (by simp)) fun a2 h2 ↦ ?_
      refine WP.spec_bind (index.spec b 2#usize (by simp)) fun b2 h2' ↦ ?_
      have h2 : a2 = a.val[2]! := h2
      have h2' : b2 = b.val[2]! := h2'
      rw [WP.spec_ok]
      refine decide_eq_decide.2 ?_
      rw [hx, ← h0, ← h0', ← h1, ← h1', ← h2, ← h2']
      exact ⟨fun h ↦ ⟨e0, e1, h⟩, fun h ↦ h.2.2⟩
    · rw [ite_eq_right e1, WP.spec_ok, decide_eq_false]
      rw [hx, ← h1, ← h1']
      exact fun h ↦ e1 h.2.1
  · rw [ite_eq_right e0, WP.spec_ok, decide_eq_false]
    rw [hx, ← h0, ← h0']
    exact fun h ↦ e0 h.1

/-- What `verify` answers for a claim that was `valid` before and leads to the root `k`. -/
def Verdict (roots : Array (Array Std.U64 3#usize) 8#usize) (claim : lanes.Claim) (valid : Bool) (k : ℕ) (r : Bool) :
    Prop :=
  (valid = false → r = false) ∧ (valid = true → ∀ g h, Holds roots.val[k]! g → Holds claim.root h →
    r = (g == h))

theorem verify_loop1.spec (n : ℕ) (claims : Slice lanes.Claim) (count : Std.Usize)
    (hc : count.val = claims.length) (hw : claims.length ≤ 8) (valid : Array Bool 8#usize)
    (roots : Array (Array Std.U64 3#usize) 8#usize) (v : Array Bool 8#usize) (k : Std.Usize)
    (hk : k.val + n = claims.length)
    (hr : ∀ l < k.val, Verdict roots claims.val[l]! valid.val[l]! l v.val[l]!)
    (hf : ∀ l, k.val ≤ l → v.val[l]! = valid.val[l]!) :
    lanes.verify_loop1 claims count v roots k ⦃ r =>
      ∀ l < claims.length, Verdict roots claims.val[l]! valid.val[l]! l r.val[l]! ⦄ := by
  induction n generalizing v k with
  | zero =>
    rw [lanes.verify_loop1, ite_eq_right (by scalar_tac), WP.spec_ok]
    rwa [show k.val = claims.length by omega] at hr
  | succ n ih =>
    have hkc : k.val < claims.length := by omega
    rw [lanes.verify_loop1, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (index.spec v k (by simp; omega)) fun b hb ↦ ?_
    rw [hf _ le_rfl] at hb
    refine WP.spec_bind (Pₘ := Verdict roots claims.val[k.val]! valid.val[k.val]! k.val) ?_
      fun b1 hb1 ↦ ?_
    · rw [← hb]
      cases b with
      | false =>
        rw [ite_eq_right (by simp), WP.spec_ok]
        exact ⟨fun _ ↦ rfl, fun h ↦ by simp at h⟩
      | true =>
        rw [ite_eq_left rfl]
        refine WP.spec_bind (index.spec roots k (by simp; omega)) fun a ha ↦ ?_
        refine WP.spec_bind (slice_index.spec claims k hkc) fun c hc ↦ ?_
        refine WP.spec_mono (same.spec a c.root) fun r hr ↦
          ⟨fun h ↦ by simp at h, fun _ g h hg hh ↦ ?_⟩
        rw [← hc] at hh
        rw [hr, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, Holds.eq_iff (by rw [ha]; exact hg) hh]
    refine WP.spec_bind (update.spec v k b1 (by simp; omega)) fun v1 hv1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    refine ih v1 k1 (by omega) (fill
      (f := fun l a ↦ Verdict roots claims.val[l]! valid.val[l]! l a) hv1 hk1 hb1 hr)
      fun l hl ↦ ?_
    rw [hv1, ite_eq_right (by omega)]
    exact hf l (by omega)

end libxmss.Proofs
