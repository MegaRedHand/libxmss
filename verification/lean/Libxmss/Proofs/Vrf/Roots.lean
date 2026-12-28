import Libxmss.Proofs.Vrf.Stack

/-! # leanVRF: the secrets of a batch, its leaves and the node above them -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.Vrf

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- The top of the stack, lane by lane. -/
theorem out_loop.spec (stack : Array (Array S 5#usize) 11#usize) (x : ℕ → Bytes)
    (hx : ∀ k < K.width, LaneHolds K stack.val[10]! k (x k)) (n : ℕ) :
    ∀ (out : Array (Array Std.U8 40#usize) 8#usize) (k : Std.Usize), k.val + n = K.width →
      (∀ i < k.val, bytes out.val[i]!.val = x i) →
      vrf_lanes.roots_loop1 L stack out k ⦃ r => ∀ i < K.width, bytes r.val[i]!.val = x i ⦄ := by
  have h8 := K.width_le
  induction n with
  | zero =>
    intro out k hk ho
    rw [vrf_lanes.roots_loop1]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    exact fun i hi ↦ ho i (by omega)
  | succ n ih =>
    intro out k hk ho
    rw [vrf_lanes.roots_loop1]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    simp only [lift, bind_ok]
    have h10 : (UScalar.cast .Usize vrf_lanes.BATCH_LOG).val = 10 := by
      rw [U32.cast_Usize_val_eq, vrf_lanes.BATCH_LOG]; rfl
    refine WP.spec_bind (index.spec stack _ (by rw [h10]; simp)) fun a ha ↦ ?_
    refine WP.spec_bind (lane.spec K a k (by omega)) fun b hb ↦ ?_
    refine WP.spec_bind (value_of.spec b) fun c hc ↦ ?_
    refine WP.spec_bind (update.spec out k c (by simp; omega)) fun out1 h1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    replace hk1 : k1.val = k.val + 1 := hk1
    refine ih out1 k1 (by omega) fun i hi ↦ ?_
    rw [h1]
    by_cases e : i = k.val
    · rw [ite_eq_left e, e]
      exact hc _ (hb _ (by rw [ha, h10]; exact hx _ (by omega)))
    · rw [ite_eq_right e]
      exact ho i (by omega)

/-- `roots` gives the node above all slots of each of the next batches, one for each lane. -/
theorem roots.lanes (seed : Array Std.U8 32#usize) (first : Std.U64) (h : first.val + 8 ≤ 2 ^ 54) :
    vrf_lanes.roots L seed first ⦃ r => ∀ k < K.width,
      bytes r.val[k]!.val = pyNode (bytes seed.val) 10 (first.val + k) ⦄ := by
  have h8 := K.width_le
  have h10 : vrf_lanes.BATCH_LOG.val = 10 := by rw [vrf_lanes.BATCH_LOG]; rfl
  unfold vrf_lanes.roots
  refine WP.spec_bind (consecutive.spec K first (by omega)) fun batches hb ↦ ?_
  refine WP.spec_bind (K.shl _ _ (by omega)) fun base hbase ↦ ?_
  refine WP.spec_bind (seed_words.spec seed) fun words hw ↦ ?_
  refine WP.spec_bind (secrets.spec K (bytes seed.val) (by simp) words hw batches) fun s hs ↦ ?_
  refine WP.spec_bind (K.splat _) fun zero _ ↦ ?_
  refine WP.spec_bind (stack_loop.spec K base 1024 s _ 0#usize rfl hs.1) fun stack hst ↦ ?_
  refine out_loop.spec K stack _ (fun k hk ↦ ?_) K.width _ 0#usize (by simp) (by simp)
  have h := hst k hk (bytes seed.val) (first.val + k) (by omega) (by rw [hbase k hk, hb k hk, h10])
    (hs.2 k hk _ (hb k hk)) (fun z _ ho ↦ by simp at ho) 10 le_rfl (by decide)
  rwa [show (1024 * (first.val + k) + 1024) / 2 ^ 10 - 1 = first.val + k by omega] at h

/-! ### Some leaves of one batch -/

/-- The secrets of the first slots of a batch, from the first lane. -/
theorem own_loop.spec (skip count : Std.Usize) (hc : skip.val + count.val ≤ 1024) (seed : Bytes)
    (batch n : ℕ) : ∀ (s : vrf_lanes.Secrets S) (own : Array (Array Std.U64 5#usize) 1024#usize)
    (j : Std.Usize), j.val + n = skip.val + count.val → s.at.val ≤ 17 →
    StreamAt K s 0 seed batch (5 * j.val) →
    (∀ i < j.val, Holds own.val[i]! (LeanVrf.secret seed (1024 * batch + i))) →
    vrf_lanes.leaf_run_loop0 L skip count s own j ⦃ r => ∀ i < skip.val + count.val,
      Holds r.val[i]! (LeanVrf.secret seed (1024 * batch + i)) ⦄ := by
  induction n with
  | zero =>
    intro s own j hj _ _ ho
    rw [vrf_lanes.leaf_run_loop0]
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i hi ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    exact fun i hi ↦ ho i (by omega)
  | succ n ih =>
    intro s own j hj hs hst ho
    rw [vrf_lanes.leaf_run_loop0]
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i hi ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (next.spec K s hs) ?_
    rintro ⟨a, s1⟩ ⟨hs1, ha⟩
    obtain ⟨a1, a2⟩ := ha 0 K.width_pos seed batch j.val (by omega) hst
    refine WP.spec_bind (lane.spec K a 0#usize K.width_pos) fun b hb ↦ ?_
    refine WP.spec_bind (update.spec own j b (by simp; omega)) fun own1 h1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun j1 hj1 ↦ ?_
    replace hj1 : j1.val = j.val + 1 := hj1
    refine ih s1 own1 j1 (by omega) hs1 (hj1 ▸ a2) fun i hi ↦ ?_
    rw [h1]
    by_cases e : i = j.val
    · rw [ite_eq_left e, e]
      exact hb _ a1
    · rw [ite_eq_right e]
      exact ho i (by omega)

omit [Inhabited S] in
/-- The secrets of the next leaves, one for each lane. -/
theorem take_loop.spec (skip count : Std.Usize) (hc : skip.val + count.val ≤ 1024)
    (own : Array (Array Std.U64 5#usize) 1024#usize) (j : Std.Usize) (hj : j.val < count.val) (n : ℕ) :
    ∀ (x : Array (Array Std.U64 5#usize) 8#usize) (k : Std.Usize),
      k.val + n = min K.width (count.val - j.val) →
      (∀ i < k.val, x.val[i]! = own.val[skip.val + j.val + i]!) →
      vrf_lanes.leaf_run_loop1_loop0 L skip count own j x k ⦃ r => ∀ i < K.width,
        i < count.val - j.val → r.val[i]! = own.val[skip.val + j.val + i]! ⦄ := by
  have h8 := K.width_le
  induction n with
  | zero =>
    intro x k hk hx
    rw [vrf_lanes.leaf_run_loop1_loop0]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    have done : (ok x : Result _) ⦃ r => ∀ i < K.width, i < count.val - j.val →
        r.val[i]! = own.val[skip.val + j.val + i]! ⦄ := by
      rw [WP.spec_ok]
      exact fun i _ _ ↦ hx i (by omega)
    by_cases h : k < w
    · rw [ite_eq_left h]
      refine WP.spec_bind (UScalar.sub_spec (by omega)) fun i1 hi1 ↦ ?_
      rw [ite_eq_right (by scalar_tac)]
      exact done
    · rw [ite_eq_right h]
      exact done
  | succ n ih =>
    intro x k hk hx
    rw [vrf_lanes.leaf_run_loop1_loop0]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (UScalar.sub_spec (by omega)) fun i1 hi1 ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i2 hi2 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i3 hi3 ↦ ?_
    refine WP.spec_bind (index.spec own i3 (by simp; omega)) fun a ha ↦ ?_
    refine WP.spec_bind (update.spec x k a (by simp; omega)) fun x1 h1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    replace hk1 : k1.val = k.val + 1 := hk1
    refine ih x1 k1 (by omega) fun i hi ↦ ?_
    rw [h1]
    by_cases e : i = k.val
    · rw [ite_eq_left e, ha, hi3, hi2, e]
    · rw [ite_eq_right e]
      exact hx i (by omega)

include K in
/-- The leaves from slot `first` on, `K.width` at a time. -/
theorem run_loop.spec (skip count : Std.Usize) (hc : skip.val + count.val ≤ 1024)
    (own : Array (Array Std.U64 5#usize) 1024#usize) (seed : Bytes) (first : Std.U64)
    (hf : first.val < 2 ^ 63) (ho : ∀ i < count.val,
      Holds own.val[skip.val + i]! (LeanVrf.secret seed (first.val + i))) (n : ℕ) :
    ∀ (out : alloc.vec.Vec (Array Std.U8 40#usize)) (j : Std.Usize), count.val ≤ j.val + n →
      j.val ≤ count.val + 8 → out.val.length = min j.val count.val →
      (∀ i < out.val.length, bytes out.val[i]!.val = pyNode seed 0 (first.val + i)) →
      vrf_lanes.leaf_run_loop1 L skip count own first out j ⦃ r => r.val.length = count.val ∧
        ∀ i < count.val, bytes r.val[i]!.val = pyNode seed 0 (first.val + i) ⦄ := by
  have h8 := K.width_le
  have h0 := K.width_pos
  induction n with
  | zero =>
    intro out j hn _ hl hx
    rw [vrf_lanes.leaf_run_loop1, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨by omega, fun i hi ↦ hx i (by omega)⟩
  | succ n ih =>
    intro out j hn hj hl hx
    rw [vrf_lanes.leaf_run_loop1]
    by_cases h : j.val < count.val
    · rw [ite_eq_left (by scalar_tac)]
      refine WP.spec_bind (take_loop.spec K skip count hc own j h _ _ 0#usize (Nat.zero_add _)
        (by simp)) fun x hx1 ↦ ?_
      refine WP.spec_bind (load.spec K x) fun a ha ↦ ?_
      simp only [lift, bind_ok]
      have hcast : (UScalar.cast .U64 j).val = j.val :=
        UScalar.cast_val_mod_pow_of_inBounds_eq .U64 j (by simp; omega)
      refine WP.spec_bind (UScalar.add_spec (by rw [hcast]; scalar_tac)) fun i1 hi1 ↦ ?_
      rw [hcast] at hi1
      refine WP.spec_bind (consecutive.spec K i1 (by omega)) fun t ht ↦ ?_
      refine WP.spec_bind (leaves.spec K a t) fun v hv ↦ ?_
      refine WP.spec_bind (UScalar.sub_spec h.le) fun i2 hi2 ↦ ?_
      replace hi2 : i2.val = count.val - j.val := by omega
      refine WP.spec_bind (append.spec K out v i2 (by omega)
        (fun k ↦ pyNode seed 0 (first.val + (j.val + k))) fun k hk hk2 ↦ ?_) fun out1 h1 ↦ ?_
      · refine hv k hk _ _ (by omega) (ha k hk _ ?_) ?_
        · rw [hx1 k hk (by omega), Nat.add_assoc]
          exact ho _ (by omega)
        · rw [ht k hk, hi1, Nat.add_assoc]
      obtain ⟨l1, l2, l3⟩ := h1
      refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun j1 hj1 ↦ ?_
      refine ih out1 j1 (by omega) (by omega) (by omega) fun i hi ↦ ?_
      by_cases hio : i < out.val.length
      · rw [l2 i hio]
        exact hx i hio
      · have := l3 (i - out.val.length) (by omega)
        rwa [show out.val.length + (i - out.val.length) = i by omega,
          show j.val + (i - out.val.length) = i by omega] at this
    · rw [ite_eq_right (by scalar_tac), WP.spec_ok]
      exact ⟨by omega, fun i hi ↦ hx i (by omega)⟩

include K in
/-- `leaf_run` gives the leaves of `count` slots of a batch, and one of their secrets. -/
theorem leaf_run.lanes {T : Type} [Inhabited T] {M : kernels.Lane T} (K' : Lawful M)
    (seed : Array Std.U8 32#usize) (batch : Std.U64) (skip count wanted : Std.Usize)
    (hb : batch.val < 2 ^ 53) (hc : skip.val + count.val ≤ 1024) (hw : wanted.val < count.val) :
    vrf_lanes.leaf_run L M seed batch skip count wanted ⦃ r =>
      bytes r.1.val = LeanVrf.secret (bytes seed.val) (1024 * batch.val + skip.val + wanted.val) ∧
        r.2.val.length = count.val ∧ ∀ i < count.val,
          bytes r.2.val[i]!.val = pyNode (bytes seed.val) 0 (1024 * batch.val + skip.val + i) ⦄ := by
  have h10 : vrf_lanes.BATCH_LOG.val = 10 := by rw [vrf_lanes.BATCH_LOG]; rfl
  unfold vrf_lanes.leaf_run
  refine WP.spec_bind (seed_words.spec seed) fun words hwords ↦ ?_
  refine WP.spec_bind (K'.splat batch) fun t ht ↦ ?_
  refine WP.spec_bind (secrets.spec K' (bytes seed.val) (by simp) words hwords t) fun s hs ↦ ?_
  refine WP.spec_bind (own_loop.spec K' skip count hc (bytes seed.val) batch.val _ s _ 0#usize
    (Nat.zero_add _) hs.1 (hs.2 0 K'.width_pos _ ((ht 0 K'.width_pos).trans (word_ofNat batch)))
    (fun i hi ↦ absurd hi (Nat.not_lt_zero i))) fun own ho ↦ ?_
  refine WP.spec_bind (U64.ShiftLeft_spec batch _ (by omega)) fun i hi ↦ ?_
  replace hi : i.val = 1024 * batch.val := by
    rw [hi.1, h10, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U64.size, U64.numBits] <;> omega
  simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U64 skip).val = skip.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U64 skip (by simp; omega)
  refine WP.spec_bind (UScalar.add_spec (by rw [hcast]; scalar_tac)) fun first hf ↦ ?_
  replace hf : first.val = 1024 * batch.val + skip.val := by rw [hf, hcast, hi]
  refine WP.spec_bind (run_loop.spec K skip count hc own (bytes seed.val) first (by omega)
    (fun i hi ↦ by rw [hf, Nat.add_assoc]; exact ho _ (by omega)) count.val _ 0#usize
    (Nat.le_add_left ..) (Nat.zero_le _) (Nat.zero_min _).symm (fun i hi ↦ absurd hi (Nat.not_lt_zero i)))
    fun out hout ↦ ?_
  refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i2 hi2 ↦ ?_
  refine WP.spec_bind (index.spec own i2 (by simp; omega)) fun a ha ↦ ?_
  refine WP.spec_bind (value_of.spec a) fun b hb ↦ ?_
  rw [WP.spec_ok]
  refine ⟨hb _ ?_, hout.1, fun i hi ↦ ?_⟩
  · rw [ha, hi2, Nat.add_assoc]
    exact ho _ (by omega)
  · rw [hout.2 i hi, hf]

end libxmss.Proofs.Vrf
