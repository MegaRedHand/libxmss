import Libxmss.Proofs.Vrf.Words

/-! # leanVRF: the nodes above pairs of nodes -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.Vrf

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

omit [Inhabited S] in
include K in
/-- The words of every other value from `at` on, as far as there are any. -/
theorem gather_loop.spec (below : Slice (Array Std.U8 40#usize)) («at» : Std.Usize)
    (h : «at».val + 2 * K.width ≤ 2 ^ 32 + 1) (n : ℕ) :
    ∀ (x : Array (Array Std.U64 5#usize) 8#usize) (k : Std.Usize), k.val + n = K.width →
      (∀ i < k.val, Holds x.val[i]! (bytes below.val[«at».val + 2 * i]!.val)) →
      vrf_lanes.gather_loop L below «at» x k ⦃ r => ∀ i < K.width, «at».val + 2 * i < below.length →
        Holds r.val[i]! (bytes below.val[«at».val + 2 * i]!.val) ⦄ := by
  have h8 := K.width_le
  induction n with
  | zero =>
    intro x k hk hx
    rw [vrf_lanes.gather_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    exact fun i hi _ ↦ hx i (by omega)
  | succ n ih =>
    intro x k hk hx
    rw [vrf_lanes.gather_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (UScalar.mul_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
    replace hi1 : i1.val = 2 * k.val := hi1
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i2 hi2 ↦ ?_
    by_cases hlt : i2.val < below.length
    · rw [ite_eq_left (by scalar_tac)]
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i4 hi4 ↦ ?_
      refine WP.spec_bind (Slice.index_usize_spec below i4 (by omega)) fun a ha ↦ ?_
      refine WP.spec_bind (words_of.spec a) fun b hb ↦ ?_
      refine WP.spec_bind (update.spec x k b (by simp; omega)) fun x' hx' ↦ ?_
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k' hk' ↦ ?_
      replace hk' : k'.val = k.val + 1 := hk'
      refine ih x' k' (by omega) fun i hi ↦ ?_
      rw [hx']
      by_cases hik : i = k.val
      · have hl : «at».val + 2 * k.val < below.val.length := by rw [← hi1, ← hi2]; exact hlt
        have e : a = below.val[«at».val + 2 * k.val]! := by
          rw [ha, getElem!_pos below.val _ hl]; simp only [hi4, hi1]
        rw [ite_eq_left hik, hik, ← e]
        exact hb
      · rw [ite_eq_right hik]
        exact hx i (by omega)
    · rw [ite_eq_right (by scalar_tac), WP.spec_ok]
      exact fun i _ hb ↦ hx i (by omega)

theorem gather.spec (below : Slice (Array Std.U8 40#usize)) («at» : Std.Usize)
    (h : «at».val + 2 * K.width ≤ 2 ^ 32 + 1) :
    vrf_lanes.gather L below «at» ⦃ r => ∀ k < K.width, «at».val + 2 * k < below.length →
      LaneHolds K r k (bytes below.val[«at».val + 2 * k]!.val) ⦄ := by
  unfold vrf_lanes.gather
  refine WP.spec_bind (gather_loop.spec K below «at» h K.width _ 0#usize (by simp)
    fun i hi ↦ by simp at hi) fun x hx ↦ ?_
  exact WP.spec_mono (load.spec K x) fun r hr k hk hb ↦ hr k hk _ (hx k hk hb)

include K in
/-- The nodes from `j` on, `K.width` at a time. As `j` is a multiple of the width, and the width divides
`2^31`, no index goes past `2^32`. -/
theorem pairs_loop.spec (below : Slice (Array Std.U8 40#usize)) (h : below.length < 2 ^ 32)
    (count : Std.Usize) (hc : count.val = below.length / 2) (n : ℕ) :
    ∀ (out : alloc.vec.Vec (Array Std.U8 40#usize)) (j : Std.Usize), count.val - j.val ≤ n →
      K.width ∣ j.val → out.val.length = min j.val count.val →
      (∀ i < min j.val count.val, bytes out.val[i]!.val =
        LeanVrf.node (bytes below.val[2 * i]!.val) (bytes below.val[2 * i + 1]!.val)) →
      vrf_lanes.pairs_loop L below count out j ⦃ r => r.val.length = count.val ∧
        ∀ i < count.val, bytes r.val[i]!.val =
          LeanVrf.node (bytes below.val[2 * i]!.val) (bytes below.val[2 * i + 1]!.val) ⦄ := by
  have h0 := K.width_pos
  have h8 := K.width_le
  induction n with
  | zero =>
    intro out j hn _ hl ho
    rw [vrf_lanes.pairs_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    rw [show min j.val count.val = count.val by omega] at hl ho
    exact ⟨hl, ho⟩
  | succ n ih =>
    intro out j hn hj hl ho
    rw [vrf_lanes.pairs_loop]
    by_cases hlt : j.val < count.val
    · have hw : j.val + K.width ≤ 2 ^ 31 := by
        rcases K.width_cases with e | e | e | e <;> rw [e] at hj ⊢ <;> omega
      rw [ite_eq_left (by scalar_tac)]
      rw [show min j.val count.val = j.val by omega] at hl ho
      refine WP.spec_bind (UScalar.mul_spec (by scalar_tac)) fun i hi ↦ ?_
      replace hi : i.val = 2 * j.val := hi
      refine WP.spec_bind (gather.spec K below i (by omega)) fun l hleft ↦ ?_
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
      replace hi1 : i1.val = i.val + 1 := hi1
      refine WP.spec_bind (gather.spec K below i1 (by omega)) fun r hright ↦ ?_
      refine WP.spec_bind (nodes.spec K l r) fun a ha ↦ ?_
      refine WP.spec_bind (UScalar.sub_spec (by omega)) fun i2 hi2 ↦ ?_
      refine WP.spec_bind (append.spec K out a i2 (by omega) (fun k ↦ LeanVrf.node
        (bytes below.val[2 * (j.val + k)]!.val) (bytes below.val[2 * (j.val + k) + 1]!.val))
          fun k hk hkc ↦ ?_) fun out' ho' ↦ ?_
      · have e1 := hleft k hk (by omega)
        have e2 := hright k hk (by omega)
        rw [show i.val + 2 * k = 2 * (j.val + k) by omega] at e1
        rw [show i1.val + 2 * k = 2 * (j.val + k) + 1 by omega] at e2
        exact ha k hk _ _ e1 e2
      refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun j' hj' ↦ ?_
      rw [hw] at hj'
      obtain ⟨o1, o2, o3⟩ := ho'
      refine ih out' j' (by omega) (hj' ▸ hj.add (dvd_refl _)) (by omega) fun i hi ↦ ?_
      by_cases hij : i < j.val
      · rw [o2 i (by omega)]
        exact ho i hij
      · have := o3 (i - j.val) (by omega)
        rwa [hl, show j.val + (i - j.val) = i by omega] at this
    · rw [ite_eq_right (by scalar_tac), WP.spec_ok]
      rw [show min j.val count.val = count.val by omega] at hl ho
      exact ⟨hl, ho⟩

include K in
/-- `pairs` gives the nodes above whole pairs of nodes, on every lawful kernel. -/
theorem pairs.lanes (below : Slice (Array Std.U8 40#usize)) (h : below.length < 2 ^ 32) :
    vrf_lanes.pairs L below ⦃ r => r.val.length = below.length / 2 ∧
      ∀ i < below.length / 2, bytes r.val[i]!.val =
        LeanVrf.node (bytes below.val[2 * i]!.val) (bytes below.val[2 * i + 1]!.val) ⦄ := by
  unfold vrf_lanes.pairs
  refine WP.spec_bind (Usize.div_spec _ (by simp)) fun count hc ↦ ?_
  replace hc : count.val = below.length / 2 := by simpa using hc
  rw [← hc]
  exact pairs_loop.spec K below h count hc _ _ 0#usize le_rfl (dvd_zero _) (by simp) (by simp)

end libxmss.Proofs.Vrf
