import Libxmss.Proofs.Lanes.Chains.Group
import Libxmss.Proofs.Lanes.Subtree.Leaves

/-! # One step of all chains, and the loops of `open` -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- Between `c` and `c'`, chain `i` took step `j` if it was due, and stayed otherwise. -/
def Stepped (keys : Array lanes.Key 8#usize) (c c' : lanes.Chains) (j i : ℕ) : Prop :=
  (Active c.«from» c.«to» j i → ∀ P x : Bytes, Holds (keys.val[i / 80]!).p P →
    Holds c.values.val[i]! x → Holds c'.values.val[i]!
      (run (Spec.th P (Spec.adrs Spec.CHAIN (keys.val[i / 80]!).e.val (i % 80) j) x))) ∧
  (¬ Active c.«from» c.«to» j i → c'.values.val[i]! = c.values.val[i]!)

/-- A step of the chains of a group. -/
def GroupStepped (keys : Array lanes.Key 8#usize) (c c' : lanes.Chains) (j lo hi : ℕ) : Prop :=
  c'.«from» = c.«from» ∧ c'.«to» = c.«to» ∧ (∀ i, lo ≤ i → i < hi → Stepped keys c c' j i) ∧
    ∀ i, i < lo ∨ hi ≤ i → c'.values.val[i]! = c.values.val[i]!

theorem GroupStepped.trans {keys : Array lanes.Key 8#usize} {c c1 c2 : lanes.Chains}
    {j lo mid hi : ℕ} (h1 : GroupStepped keys c c1 j lo mid) (h2 : GroupStepped keys c1 c2 j mid hi)
    (hl : lo ≤ mid) (hm : mid ≤ hi) : GroupStepped keys c c2 j lo hi := by
  obtain ⟨f1, t1, s1, o1⟩ := h1
  obtain ⟨f2, t2, s2, o2⟩ := h2
  refine ⟨f2.trans f1, t2.trans t1, fun i hi1 hi2 ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases him : i < mid
    · have := s1 i hi1 him
      rw [Stepped, o2 i (.inl him)]
      exact this
    · have := s2 i (by omega) hi2
      rw [Stepped, f1, t1, o1 i (.inr (by omega))] at this
      exact this
  · rw [o2 i (by omega), o1 i (by omega)]

include K in
theorem steps_loop.spec (n : ℕ) (keys : Array lanes.Key 8#usize) (c : lanes.Chains)
    (stop : Std.Usize) (hs : stop.val ≤ 640) (j : Std.U8) (position : S)
    (hp : ∀ k < K.width, K.lane position k = field j.val) (next : Std.Usize)
    (hle : next.val ≤ stop.val) (hn : stop.val - next.val ≤ n) :
    lanes.steps_loop L keys c stop j position next ⦃ c' =>
      GroupStepped keys c c' j.val next.val stop.val ⦄ := by
  induction n generalizing c next with
  | zero =>
    rw [lanes.steps_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨rfl, rfl, fun _ _ _ ↦ by omega, fun _ _ ↦ rfl⟩
  | succ n ih =>
    rw [lanes.steps_loop]
    by_cases hlt : next < stop
    · rw [ite_eq_left hlt]
      refine WP.spec_bind (group.spec K c j next stop hs (by scalar_tac)) fun g hg ↦ ?_
      obtain ⟨hg, hw, hgs, hgn⟩ := hg
      by_cases h0 : g.count > 0#usize
      · rw [ite_eq_left h0]
        refine WP.spec_bind (load_group.spec K keys c g hg.lt) fun s hs ↦ ?_
        refine WP.spec_bind (chain_step.spec K _ _ _ _ _) fun v hv ↦ ?_
        refine WP.spec_bind (store_group_loop.spec K _ c g v hg.lt hw hg.inj 0#usize
          (by simp; rfl)) fun c1 hc1 ↦ ?_
        obtain ⟨h1, h2, h3, h4⟩ := hc1
        refine WP.spec_mono (ih c1 g.next hgs (by omega)) fun c2 hc2 ↦ ?_
        refine GroupStepped.trans ⟨h1, h2, fun i hi1 hi2 ↦ ⟨fun ha P x hP hx ↦ ?_, fun ha ↦ ?_⟩,
          fun i hi ↦ ?_⟩ hc2 hgn.le hgs
        · obtain ⟨k, hk, rfl⟩ := hg.all i hi1 hi2 ha
          obtain ⟨s1, s2, s3, s4⟩ := hs k (by omega)
          exact h3 k (by simp) hk _ (hv k (by omega) P x _ _ _ (by scalar_tac) (by omega)
            (by scalar_tac) (s1 P hP) (s4 x hx) s2 s3 (hp k (by omega)))
        · exact h4 i fun l _ hl he ↦ ha (he ▸ (hg.mem l hl).2.2)
        · refine h4 i fun l _ hl he ↦ ?_
          have := hg.mem l hl
          omega
      · rw [ite_eq_right h0]
        have h0 : g.count.val = 0 := by scalar_tac
        refine WP.spec_mono (ih c g.next hgs (by omega)) fun c2 hc2 ↦ ?_
        refine GroupStepped.trans ⟨rfl, rfl, fun i hi1 hi2 ↦ ⟨fun ha ↦ ?_, fun _ ↦ rfl⟩,
          fun _ _ ↦ rfl⟩ hc2 hgn.le hgs
        obtain ⟨k, hk, -⟩ := hg.all i hi1 hi2 ha
        omega
    · rw [ite_eq_right hlt, WP.spec_ok]
      have : ¬ next.val < stop.val := by scalar_tac
      exact ⟨rfl, rfl, fun _ _ _ ↦ by omega, fun _ _ ↦ rfl⟩

include K in
/-- `steps` takes step `j` in every chain below `stop` that is due. -/
theorem steps.spec (keys : Array lanes.Key 8#usize) (c : lanes.Chains) (stop : Std.Usize)
    (hs : stop.val ≤ 640) (j : Std.U8) : lanes.steps L keys c stop j ⦃ c' =>
      GroupStepped keys c c' j.val 0 stop.val ⦄ := by
  have hj : (UScalar.cast .U32 j).val = j.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U32 j (by simp; scalar_tac)
  rw [lanes.steps]
  simp only [lift, bind_ok]
  refine WP.spec_bind (swap.spec _) fun i hi ↦ ?_
  refine WP.spec_bind (K.splat i) fun t ht ↦ ?_
  exact steps_loop.spec K _ keys c stop hs j t (fun k hk ↦ by rw [ht k hk, hi, hj]) 0#usize
    (by simp) le_rfl

include K in
/-- `open` puts the secrets in the first 80 chains, to be walked to the digits. -/
theorem open_loop0.spec (n : ℕ) (x : Array Std.U8 80#usize) (starts : Array S 204#usize)
    (f : ℕ → Bytes) (hs : ∀ i : Std.Usize, i.val < 80 →
      lanes.take L starts i ⦃ v => K.Holds v 0 (f i.val) ⦄)
    (v : Array (Array Std.U64 3#usize) 640#usize) (b : Array Std.U8 640#usize) (i : Std.Usize)
    (hn : i.val + n = 80) (hv : ∀ k < i.val, Holds v.val[k]! (f k))
    (hb : ∀ k < 640, b.val[k]! = if k < i.val then x.val[k]! else 0#u8) :
    lanes.open_loop0 L x starts v b i ⦃ r => (∀ k < 80, Holds r.1.val[k]! (f k)) ∧
      ∀ k < 640, r.2.val[k]! = if k < 80 then x.val[k]! else 0#u8 ⦄ := by
  induction n generalizing v b i with
  | zero =>
    rw [lanes.open_loop0, ite_eq_right (by rw [Wots.lt_V]; omega), WP.spec_ok]
    rw [show i.val = 80 by omega] at hv hb
    exact ⟨hv, hb⟩
  | succ n ih =>
    have hi : i.val < 80 := by omega
    rw [lanes.open_loop0, ite_eq_left (Wots.lt_V.2 hi)]
    refine WP.spec_bind (hs i hi) fun a ha ↦ ?_
    refine WP.spec_bind (lanes_lane.spec K a 0#usize _ K.width_pos ha) fun w hw ↦ ?_
    refine WP.spec_bind (update.spec v i w (by simp; omega)) fun v1 hv1 ↦ ?_
    refine WP.spec_bind (index.spec x i (by simpa using hi)) fun y hy ↦ ?_
    refine WP.spec_bind (update.spec b i y (by simp; omega)) fun b1 hb1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
    have hi1 : i1.val = i.val + 1 := by simpa using hi1
    refine ih v1 b1 i1 (by omega) (fun k hk ↦ ?_) fun k hk ↦ ?_
    · rw [hv1]
      by_cases hki : k = i.val
      · rw [ite_eq_left hki, hki]; exact hw
      · rw [ite_eq_right hki]; exact hv k (by omega)
    · rw [hb1]
      by_cases hki : k = i.val
      · rw [ite_eq_left hki, ite_eq_left (by omega), hy, hki]
      · rw [ite_eq_right hki, hb k hk]
        by_cases h : k < i.val
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- `open` writes the values of the first 80 chains as bytes. -/
theorem open_loop1.spec (n : ℕ) (c : lanes.Chains) (f : ℕ → Bytes)
    (hf : ∀ k < 80, Holds c.values.val[k]! (f k)) (out : Array Std.U8 1600#usize) (i : Std.Usize)
    (hn : i.val + n = 80) (ho : ∀ k < i.val, Wots.chunk (bytes out.val) k = f k) :
    lanes.open_loop1 c out i ⦃ r => ∀ k < 80, Wots.chunk (bytes r.val) k = f k ⦄ := by
  induction n generalizing out i with
  | zero =>
    rw [lanes.open_loop1, ite_eq_right (by rw [Wots.lt_V]; omega), WP.spec_ok]
    exact fun k hk ↦ ho k (by omega)
  | succ n ih =>
    have hi : i.val < 80 := by omega
    rw [lanes.open_loop1, ite_eq_left (Wots.lt_V.2 hi)]
    refine WP.spec_bind (UScalar.mul_spec (by simp only [hash.N]; scalar_tac)) fun i1 hi1 ↦ ?_
    have hi1 : i1.val = i.val * 20 := by rw [Nat.mul_comm]; simpa [hash.N] using hi1
    refine WP.spec_bind (Wots.offset_end.spec i1 i.val hi hi1) fun i2 hi2 ↦ ?_
    obtain ⟨a, ha, ha'⟩ := exists_ok (index.spec c.values i (by simp; omega))
    obtain ⟨b, hb, hb'⟩ := exists_ok (hash_of.spec a (f i.val) (ha' ▸ hf i.val hi))
    simp only [ha, hb, lift, bind_ok]
    refine Wots.store.spec out i i1 i2 hi hi1 hi2 b (lanes.open_loop1 c) _ fun out1 i3 hi3 h ↦ ?_
    refine ih out1 i3 (by omega) fun k hk ↦ ?_
    rw [h k (by omega)]
    by_cases hki : k = i.val
    · rw [ite_eq_left hki, hb', hki]
    · rw [ite_eq_right hki, ho k (by omega)]

end libxmss.Proofs
