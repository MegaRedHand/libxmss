import Libxmss.Proofs.Hash
import Libxmss.Proofs.Wots.Bytes

/-!
# Digits

The Rust `digits` are the specification's, and `is_codeword` decides whether they sum to `T`.
-/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.Wots

/-- Rust digits as the specification's. -/
def _root_.libxmss.Proofs.digitList (x : Array Std.U8 80#usize) : List ℕ := x.val.map (·.val)

@[simp] theorem digitList_length (x : Array Std.U8 80#usize) : (digitList x).length = 80 := by
  simp [digitList]

theorem digitList_getD (x : Array Std.U8 80#usize) (i : ℕ) (h : i < 80) :
    (digitList x).getD i 0 = (x.val[i]'(by simpa using h)).val := by
  simp [digitList, List.getD_eq_getElem?_getD, h]

/-- Digit `i` of the digest `d`. -/
def digit (d : Bytes) (i : ℕ) : ℕ := (d.getD (i / 4) 0).toNat / 4 ^ (3 - i % 4) % 4

/-- The shift and the mask of the Rust are the specification's division and remainder. -/
theorem shift_mask (b k : ℕ) (h : k < 4) : (b >>> (6 - 2 * k)) &&& 3 = b / 4 ^ (3 - k) % 4 := by
  rw [Nat.shiftRight_eq_div_pow, show 6 - 2 * k = 2 * (3 - k) by omega, pow_mul]
  exact Nat.and_two_pow_sub_one_eq_mod _ 2

theorem digits_loop.spec (n : ℕ) (d : Array Std.U8 20#usize) (x : Array Std.U8 80#usize)
    (i : Std.Usize) (h : i.val + n = 80) :
    wots.digits_loop d x i ⦃ r => ∀ k < 80,
      (digitList r).getD k 0 =
        if k < i.val then (digitList x).getD k 0 else digit (bytes d.val) k ⦄ := by
  induction n generalizing x i with
  | zero =>
    have hi : ¬ i < wots.V := by simp only [wots.V]; scalar_tac
    rw [wots.digits_loop, ite_eq_right hi, WP.spec_ok]
    intro k hk
    rw [ite_eq_left (by omega)]
  | succ n ih =>
    have hi : i < wots.V := by simp only [wots.V]; scalar_tac
    have h4 : i.val % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [wots.digits_loop, ite_eq_left hi]
    refine WP.spec_bind (Usize.div_spec i (y := 4#usize) (by simp)) fun q hq ↦ ?_
    have hq : q.val = i.val / 4 := by simpa using hq
    refine WP.spec_bind (Array.index_usize_spec d q (by simp; omega)) fun b hb ↦ ?_
    refine WP.spec_bind (UScalar.rem_spec i (y := 4#usize) (by simp)) fun m hm ↦ ?_
    have hm : m.val = i.val % 4 := by simpa using hm
    have hc : (UScalar.cast .U32 m).val = i.val % 4 := by
      rw [UScalar.cast_val_eq, hm]; exact Nat.mod_eq_of_lt (by simp; omega)
    simp only [lift, bind_ok]
    refine WP.spec_bind (UScalar.mul_spec (by rw [hc]; scalar_tac)) fun t ht ↦ ?_
    have ht : t.val = 2 * (i.val % 4) := by rw [ht, hc]; rfl
    refine WP.spec_bind (UScalar.sub_spec (by scalar_tac)) fun s hs ↦ ?_
    have hs : s.val = 6 - 2 * (i.val % 4) := by
      have : s.val = 6 - t.val := by scalar_tac
      omega
    refine WP.spec_bind (UScalar.ShiftRight_spec b s (by simp; omega)) fun y hy ↦ ?_
    refine WP.spec_bind (Array.update_spec x i _ (by simp; omega)) fun x' hx' ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
    have hi' : i'.val = i.val + 1 := by simpa using hi'
    refine WP.spec_mono (ih x' i' (by omega)) fun r hr k hk ↦ ?_
    have hdig : (y &&& 3#u8).val = digit (bytes d.val) i.val := by
      rw [UScalar.val_and, hy.1, hs, show (3#u8).val = 3 from rfl, shift_mask _ _ h4, digit]
      congr 2
      have hl : i.val / 4 < d.val.length := by simp; omega
      simp only [bytes, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some, byte_toNat, hb, hq]
    have hset : (digitList x').getD k 0 =
        if k = i.val then digit (bytes d.val) i.val else (digitList x).getD k 0 := by
      rw [hx', digitList_getD _ _ hk, digitList_getD _ _ hk]
      simp only [Array.set_val_eq, List.getElem_set]
      by_cases hki : i.val = k
      · rw [ite_eq_left hki, ite_eq_left hki.symm, hdig]
      · rw [ite_eq_right hki, ite_eq_right (Ne.symm hki)]
    rw [hr k hk, hset, hi']
    by_cases h1 : k = i.val
    · subst h1; simp
    · by_cases h2 : k < i.val
      · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left h2]
      · rw [ite_eq_right (by omega), ite_eq_right h2]

/-- The Rust digits are the specification's. -/
theorem digits.spec (p root : Array Std.U8 20#usize) (e : Std.U32) (m : Array Std.U8 40#usize)
    (r : Array Std.U8 20#usize) :
    wots.digits p root e m r ⦃ x =>
      digitList x = run (Spec.digits (bytes p.val) (bytes root.val) e.val (bytes m.val)
        (bytes r.val)) ∧ ∀ d ∈ digitList x, d < 4 ⦄ := by
  rw [wots.digits]
  simp only [lift, bind_ok]
  refine WP.spec_bind Sponge.new.spec fun s0 h0 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h0) fun s1 h1 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h1) fun s2 h2 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h2) fun s3 h3 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h3) fun s4 h4 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h4) fun s5 h5 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h5) fun s6 h6 ↦ ?_
  refine WP.spec_bind (Sponge.keccak256.spec 20#usize _ _ h6 (by simp)) fun d hd ↦ ?_
  simp only [Array.val_to_slice, List.nil_append, FRAME_spec, to_be_bytes.spec] at hd
  refine WP.spec_mono (digits_loop.spec 80 d _ 0#usize (by simp)) fun x hx ↦ ?_
  have hx' : digitList x = (List.range 80).map (digit (bytes d.val)) := by
    refine List.ext_getElem (by simp) fun k h1 h2 ↦ ?_
    have hk : k < 80 := by simpa using h1
    have := hx k hk
    rw [ite_eq_right (by simp), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      Option.getD_some] at this
    rw [this, List.getElem_map, List.getElem_range]
  constructor
  · rw [hx', hd]
    simp only [Spec.digits, run_bind, run_pure]
    refine List.map_congr_left fun k hk ↦ ?_
    have hk : k < 80 := by simpa using hk
    simp only [digit, List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [ite_eq_left (by simp; omega)]
  · intro y hy
    rw [hx'] at hy
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    exact Nat.mod_lt _ (by decide)

theorem is_codeword_loop.spec (n : ℕ) (x : Array Std.U8 80#usize) (sum : Std.U32)
    (i : Std.Usize) (h : i.val + n = 80) (hs : sum.val ≤ i.val * 3)
    (hx : ∀ d ∈ digitList x, d < 4) :
    wots.is_codeword_loop x sum i ⦃ r =>
      r.val = sum.val + ((digitList x).drop i.val).sum ⦄ := by
  induction n generalizing sum i with
  | zero =>
    have hi : ¬ i < wots.V := by simp only [wots.V]; scalar_tac
    rw [wots.is_codeword_loop, ite_eq_right hi, WP.spec_ok, List.drop_eq_nil_of_le (by simp; omega)]
    simp
  | succ n ih =>
    have hi : i < wots.V := by simp only [wots.V]; scalar_tac
    have hl : i.val < (digitList x).length := by simp; omega
    rw [wots.is_codeword_loop, ite_eq_left hi]
    refine WP.spec_bind (Array.index_usize_spec x i (by simp; omega)) fun b hb ↦ ?_
    have hb : b.val = (digitList x)[i.val] := by simp [hb, digitList]
    have hb4 : b.val < 4 := hb ▸ hx _ (List.getElem_mem hl)
    have hc : (UScalar.cast .U32 b).val = b.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    simp only [lift, bind_ok]
    refine WP.spec_bind (UScalar.add_spec (by rw [hc]; scalar_tac)) fun sum' hsum ↦ ?_
    rw [hc] at hsum
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
    have hi' : i'.val = i.val + 1 := by simpa using hi'
    refine WP.spec_mono (ih sum' i' (by omega) (by omega)) fun r hr ↦ ?_
    rw [hr, hsum, hi', List.drop_eq_getElem_cons hl, List.sum_cons, hb]
    omega

/-- `is_codeword` decides whether digits below 4 sum to the specification's `T`. -/
theorem is_codeword.spec (x : Array Std.U8 80#usize) (hx : ∀ d ∈ digitList x, d < 4) :
    wots.is_codeword x ⦃ b => b = decide ((digitList x).sum = Spec.T) ⦄ := by
  rw [wots.is_codeword]
  refine WP.spec_bind (is_codeword_loop.spec 80 x 0#u32 0#usize (by simp) (by simp) hx)
    fun s hs ↦ ?_
  have hs : s.val = (digitList x).sum := by simpa using hs
  rw [WP.spec_ok, ← hs]
  refine decide_eq_decide.2 ?_
  simp only [wots.TARGET_SUM, Spec.T]
  constructor
  · rintro rfl; rfl
  · intro h; scalar_tac

end libxmss.Proofs.Wots
