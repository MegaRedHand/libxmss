import Libxmss.Proofs.Vrf.Official
import Libxmss.Proofs.Vrf.Secrets

/-! # leanVRF: the stack of nodes that still wait for their right sibling -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec libxmss.Proofs.Hash

namespace libxmss.Proofs.Vrf

/-- `base xor j` is slot `j` of the batch. -/
theorem slot_word (batch j : ℕ) (hj : j < 1024) :
    UInt64.ofNat batch <<< (10 : ℕ).toUInt64 ^^^ UInt64.ofNat j =
      UInt64.ofNat (1024 * batch + j) := by
  refine uint64_ext fun t ht ↦ ?_
  have h (n i : ℕ) (hi : i < 64) : (UInt64.ofNat n).toBitVec.getLsbD i = n.testBit i := by
    change (BitVec.ofNat 64 n).getLsbD i = _
    rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  rw [UInt64.toBitVec_xor, BitVec.getLsbD_xor, shl_bit _ _ _ (by decide) ht, h _ _ ht, h _ _ ht,
    h _ _ (by omega), show 1024 = 2 ^ 10 from rfl, Nat.testBit_two_pow_mul_add _ hj]
  by_cases h10 : t < 10
  · rw [ite_eq_left h10, decide_eq_false (by omega), Bool.false_and, Bool.false_xor]
  · rw [ite_eq_right h10, decide_eq_true (by omega), Bool.true_and,
      Nat.testBit_lt_two_pow (hj.trans_le (Nat.pow_le_pow_right (by decide) (by omega) :
        2 ^ 10 ≤ 2 ^ t)), Bool.xor_false]

/-! ### Which nodes wait -/

/-- A node of height `z` that has its left sibling on the stack: the one above it is complete too. -/
theorem odd_step (batch j z : ℕ) (hj : j < 1024) (hz : 2 ^ z ∣ j + 1) (h : j / 2 ^ z % 2 = 1) :
    z < 10 ∧ 2 ^ (z + 1) ∣ j + 1 ∧
      (1024 * batch + j) / 2 ^ z = 2 * ((1024 * batch + j) / 2 ^ (z + 1)) + 1 := by
  have h10 : z < 10 := by
    by_contra hc
    rw [Nat.div_eq_of_lt (hj.trans_le (Nat.pow_le_pow_right (by decide) (by omega) :
      2 ^ 10 ≤ 2 ^ z))] at h
    omega
  refine ⟨h10, ?_⟩
  interval_cases z <;> norm_num at * <;> omega

/-- The nodes that wait after one more leaf: those that waited above height `z`, and the new one. -/
theorem even_step (batch j z y : ℕ) (hz : z ≤ 10) (hd : 2 ^ z ∣ j + 1) (h : j / 2 ^ z % 2 = 0)
    (hy : y ≤ 10) (ho : (j + 1) / 2 ^ y % 2 = 1) :
    y = z ∧ (1024 * batch + (j + 1)) / 2 ^ y - 1 = (1024 * batch + j) / 2 ^ z ∨
      z < y ∧ j / 2 ^ y % 2 = 1 ∧
        (1024 * batch + (j + 1)) / 2 ^ y = (1024 * batch + j) / 2 ^ y := by
  rcases lt_trichotomy y z with hl | rfl | hl
  · obtain ⟨c, hc⟩ := (pow_dvd_pow 2 hl).trans hd
    rw [hc, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)] at ho
    omega
  · refine .inl ⟨rfl, ?_⟩
    interval_cases y <;> norm_num at * <;> omega
  · have key : (j + 1) / 2 ^ (z + 1) = j / 2 ^ (z + 1) ∧
        (1024 * batch + (j + 1)) / 2 ^ (z + 1) = (1024 * batch + j) / 2 ^ (z + 1) := by
      interval_cases z <;> norm_num at * <;> omega
    obtain ⟨c, rfl⟩ : ∃ c, y = z + 1 + c := ⟨y - (z + 1), by omega⟩
    rw [pow_add, ← Nat.div_div_eq_div_mul, key.1] at ho
    refine .inr ⟨hl, ?_, ?_⟩
    · rwa [pow_add, ← Nat.div_div_eq_div_mul]
    · rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, key.2]

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- After `j` leaves of a batch, lane `k` of the stack holds the last node of each height that waits. -/
def Waiting (stack : Array (Array S 5#usize) 11#usize) (k : ℕ) (seed : Bytes) (batch j : ℕ) : Prop :=
  ∀ z ≤ 10, j / 2 ^ z % 2 = 1 →
    LaneHolds K stack.val[z]! k (pyNode seed z ((1024 * batch + j) / 2 ^ z - 1))

/-- The nodes that a new leaf completes. -/
theorem carry_loop.spec (stack : Array (Array S 5#usize) 11#usize) (j : Std.Usize)
    (hj : j.val < 1024) (n : ℕ) : ∀ (v : Array S 5#usize) (z : Std.Usize), z.val + n = 10 →
    2 ^ z.val ∣ j.val + 1 →
    vrf_lanes.roots_loop0_loop0 L stack j v z ⦃ r => r.2.val ≤ 10 ∧ 2 ^ r.2.val ∣ j.val + 1 ∧
      j.val / 2 ^ r.2.val % 2 = 0 ∧ ∀ k < K.width, ∀ seed batch, Waiting K stack k seed batch j.val →
        LaneHolds K v k (pyNode seed z.val ((1024 * batch + j.val) / 2 ^ z.val)) →
        LaneHolds K r.1 k (pyNode seed r.2.val ((1024 * batch + j.val) / 2 ^ r.2.val)) ⦄ := by
  induction n with
  | zero =>
    intro v z hz hd
    rw [vrf_lanes.roots_loop0_loop0]
    have hb := System.Platform.numBits_eq
    refine WP.spec_bind (Usize.ShiftRight_spec j z (by omega)) fun i hi ↦ ?_
    replace hi : i.val = j.val / 2 ^ z.val := by rw [hi.1, Nat.shiftRight_eq_div_pow]
    have h0 : i.val = 0 := by rw [hi, show z.val = 10 by omega]; omega
    simp only [lift, bind_ok]
    have hand : ¬ (i &&& 1#usize = 1#usize) := by
      rw [UScalar.eq_equiv, UScalar.val_and, h0]; simp
    rw [ite_eq_right hand, WP.spec_ok]
    exact ⟨by simp only; omega, hd, by simp only; omega, fun k _ seed batch _ h ↦ h⟩
  | succ n ih =>
    intro v z hz hd
    rw [vrf_lanes.roots_loop0_loop0]
    have hb := System.Platform.numBits_eq
    refine WP.spec_bind (Usize.ShiftRight_spec j z (by omega)) fun i hi ↦ ?_
    replace hi : i.val = j.val / 2 ^ z.val := by rw [hi.1, Nat.shiftRight_eq_div_pow]
    simp only [lift, bind_ok]
    have hand : (i &&& 1#usize = 1#usize) ↔ j.val / 2 ^ z.val % 2 = 1 := by
      rw [← hi, UScalar.eq_equiv, UScalar.val_and]
      simp [Nat.and_one_is_mod]
    by_cases h : j.val / 2 ^ z.val % 2 = 1
    · rw [ite_eq_left (hand.2 h)]
      refine WP.spec_bind (index.spec stack z (by simp; omega)) fun a ha ↦ ?_
      refine WP.spec_bind (nodes.spec K a v) fun v1 h1 ↦ ?_
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun z1 hz1 ↦ ?_
      replace hz1 : z1.val = z.val + 1 := hz1
      refine WP.spec_mono (ih v1 z1 (by omega) (hz1 ▸ (odd_step 0 _ _ hj hd h).2.1))
        fun r ⟨r1, r2, r3, r4⟩ ↦ ⟨r1, r2, r3, fun k hk seed batch hw hv ↦ r4 k hk seed batch hw ?_⟩
      obtain ⟨-, -, e⟩ := odd_step batch _ _ hj hd h
      have hl := hw z.val (by omega) h
      rw [← ha, e, Nat.add_sub_cancel] at hl
      rw [e] at hv
      rw [hz1]
      exact h1 k hk _ _ hl hv
    · rw [ite_eq_right (fun e ↦ h (hand.1 e)), WP.spec_ok]
      exact ⟨by simp only; omega, hd, by simp only; omega, fun k _ seed batch _ h ↦ h⟩

/-- All leaves of the batches, one after the other. -/
theorem stack_loop.spec (base : S) (n : ℕ) : ∀ (s : vrf_lanes.Secrets S)
    (stack : Array (Array S 5#usize) 11#usize) (j : Std.Usize), j.val + n = 1024 → s.at.val ≤ 17 →
    vrf_lanes.roots_loop0 L base s stack j ⦃ r => ∀ k < K.width, ∀ seed batch,
      1024 * batch + 1024 ≤ 2 ^ 64 → K.lane base k = UInt64.ofNat batch <<< (10 : ℕ).toUInt64 →
      StreamAt K s k seed batch (5 * j.val) → Waiting K stack k seed batch j.val →
        Waiting K r k seed batch 1024 ⦄ := by
  have hB : vrf_lanes.BATCH.val = 1024 := by rw [vrf_lanes.BATCH]; rfl
  induction n with
  | zero =>
    intro s stack j hj _
    rw [vrf_lanes.roots_loop0, ite_eq_right (by scalar_tac), WP.spec_ok]
    intro k _ seed batch _ _ _ hw
    rwa [show j.val = 1024 by omega] at hw
  | succ n ih =>
    intro s stack j hj hs
    have hj' : j.val < 1024 := by omega
    rw [vrf_lanes.roots_loop0, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (next.spec K s hs) ?_
    rintro ⟨x, s1⟩ ⟨hs1, hx⟩
    simp only [lift, bind_ok]
    refine WP.spec_bind (K.splat _) fun t ht ↦ ?_
    refine WP.spec_bind (K.xor base t) fun t1 ht1 ↦ ?_
    refine WP.spec_bind (leaves.spec K x t1) fun v hv ↦ ?_
    refine WP.spec_bind (carry_loop.spec K stack j hj' 10 v 0#usize rfl (by simp)) ?_
    rintro ⟨v1, z⟩ ⟨hz, hd, he, h1⟩
    simp only at hz hd he h1
    refine WP.spec_bind (update.spec stack z v1 (by simp; omega)) fun a ha ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun j1 hj1 ↦ ?_
    replace hj1 : j1.val = j.val + 1 := hj1
    refine WP.spec_mono (ih s1 a j1 (by omega) hs1) fun r hr k hk seed batch hb hl hst hw ↦ ?_
    obtain ⟨x1, x2⟩ := hx k hk seed batch _ hj' hst
    refine hr k hk seed batch hb hl (hj1 ▸ x2) fun y hy ho ↦ ?_
    have hc : (UScalar.cast .U64 j).val = j.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U64 j (by simp; omega)
    have hslot : K.lane t1 k = UInt64.ofNat (1024 * batch + j.val) := by
      rw [ht1 k hk, ht k hk, hl, word_ofNat, hc, slot_word _ _ hj']
    have hv := h1 k hk seed batch hw (by simpa [pyNode] using hv k hk _ _ (by omega) x1 hslot)
    rw [hj1] at ho ⊢
    rw [ha]
    rcases even_step batch _ _ y hz hd he hy ho with ⟨e, e'⟩ | ⟨hzy, o, e⟩
    · rw [ite_eq_left e, e', e]
      exact hv
    · rw [ite_eq_right (by omega), e]
      exact hw y hy o

end libxmss.Proofs.Vrf
