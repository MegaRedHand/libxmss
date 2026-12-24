import Libxmss.Proofs.Wots.Digits

/-!
# The search for a randomizer

`increment` adds one to a big-endian number modulo `2^160`, and the loop of `randomizer` is the
specification's recursion. The number of attempts stays a variable until the last theorem.
-/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.Wots

/-- From byte `i` down, the loop adds one to the number that the first `i` bytes make. -/
theorem increment_loop.spec (n : ℕ) (r : Array Std.U8 20#usize) (i : Std.Usize) (h : i.val = n)
    (hn : n ≤ 20) :
    wots.increment_loop r i ⦃ r' =>
      bytes r'.val =
        Spec.be n (Spec.toNat ((bytes r.val).take n) + 1) ++ (bytes r.val).drop n ⦄ := by
  induction n generalizing r i with
  | zero =>
    have hi : ¬ i > 0#usize := by scalar_tac
    rw [wots.increment_loop, ite_eq_right hi, WP.spec_ok]
    simp [Spec.be]
  | succ n ih =>
    have hi : i > 0#usize := by scalar_tac
    have hl : n < (bytes r.val).length := by simp; omega
    rw [wots.increment_loop, ite_eq_left hi]
    refine WP.spec_bind (UScalar.sub_spec (by scalar_tac)) fun j hj ↦ ?_
    have hj : j.val = n := by have := hj.1; simp at this; omega
    refine WP.spec_bind (Array.index_usize_spec r j (by simp; omega)) fun b hb ↦ ?_
    have hb : (bytes r.val)[n] = byte b := by simp [bytes, hb, hj]
    have hq : (Spec.be n (Spec.toNat ((bytes r.val).take n))) = (bytes r.val).take n := by
      have := be_toNat ((bytes r.val).take n)
      rwa [List.length_take, Nat.min_eq_left hl.le] at this
    have hset : ∀ c : Std.U8, bytes (r.set j c).val =
        (bytes r.val).take n ++ byte c :: (bytes r.val).drop (n + 1) := fun c ↦ by
      rw [Array.set_val_eq, hj, bytes, List.map_set, ← bytes, List.set_eq_take_append_cons_drop,
        ite_eq_left hl]
    rw [← List.take_append_getElem hl, toNat_append, hb, byte_toNat]
    split
    · next hlt =>
      have hlt : b.val < 255 := by scalar_tac
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun c hc ↦ ?_
      have hc : c.val = b.val + 1 := by simpa using hc
      refine WP.spec_mono (Array.update_spec r j c (by simp; omega)) fun r' hr ↦ ?_
      rw [hr, hset, Nat.add_assoc, be_succ _ _ _ (by omega), hq, byte_eq, hc, List.append_assoc,
        List.singleton_append]
    · next hge =>
      have hge : b.val = 255 := by scalar_tac
      refine WP.spec_bind (Array.update_spec r j 0#u8 (by simp; omega)) fun r₁ hr₁ ↦ ?_
      refine WP.spec_mono (ih r₁ j hj (by omega)) fun r' hr ↦ ?_
      have hlen : ((bytes r.val).take n).length = n := by simp; omega
      rw [hr, hr₁, hset, List.take_left' hlen, List.drop_left' hlen, hge,
        show 256 * Spec.toNat ((bytes r.val).take n) + 255 + 1 =
          256 * (Spec.toNat ((bytes r.val).take n) + 1) + 0 by omega,
        be_succ _ _ _ (by omega), List.append_assoc, List.singleton_append]
      rfl

/-- `increment` adds one, big-endian, modulo `2^160`. -/
theorem increment.spec (r : Array Std.U8 20#usize) :
    wots.increment r ⦃ r' => bytes r'.val = Spec.be 20 (Spec.toNat (bytes r.val) + 1) ⦄ := by
  refine WP.spec_mono (increment_loop.spec 20 r hash.N (by simp [hash.N]) le_rfl) fun r' hr ↦ ?_
  rw [hr, List.take_of_length_le (by simp), List.drop_eq_nil_of_le (by simp), List.append_nil]

/-- The signer's limit, `2^32`. -/
theorem ATTEMPTS.spec : wots.ATTEMPTS ⦃ i => i.val = 2 ^ 32 ⦄ := by
  rw [wots.ATTEMPTS]
  refine WP.spec_mono (U64.ShiftLeft_IScalar_spec 1#u64 32#i32 (by simp) (by simp)) fun i hi ↦ ?_
  rw [hi.1, show (32#i32).toNat = 32 by decide, show (1#u64).val = 1 by decide,
    show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
  norm_num

/-- With `n` attempts left, the loop is the specification's recursion from attempt `c`. -/
theorem randomizer_loop.spec (n : ℕ) (p root : Array Std.U8 20#usize) (e : Std.U32)
    (m : Array Std.U8 40#usize) (R0 : ℕ) (r : Array Std.U8 20#usize) (c : Std.U64)
    (h : c.val + n = 2 ^ 32) (hr : bytes r.val = Spec.be 20 (R0 + c.val)) :
    wots.randomizer_loop p root e m r c ⦃ o =>
      o.map (fun (r, x) ↦ (bytes r.val, digitList x)) =
        run (Spec.randomizer (bytes p.val) (bytes root.val) e.val (bytes m.val) R0 n c.val) ⦄ := by
  induction n generalizing r c with
  | zero =>
    rw [wots.randomizer_loop]
    refine WP.spec_bind ATTEMPTS.spec fun i hi ↦ ?_
    have hc : ¬ c < i := by rw [UScalar.lt_equiv]; omega
    rw [ite_eq_right hc, WP.spec_ok, Spec.randomizer, run_pure]
    rfl
  | succ n ih =>
    rw [wots.randomizer_loop]
    refine WP.spec_bind ATTEMPTS.spec fun i hi ↦ ?_
    have hc : c < i := by rw [UScalar.lt_equiv]; omega
    rw [ite_eq_left hc]
    have hR : Spec.be Spec.N ((R0 + c.val) % 2 ^ (8 * Spec.N)) = bytes r.val := by
      rw [hr, pow_mul]
      exact be_mod 20 _
    refine WP.spec_bind (digits.spec p root e m r) fun x hx ↦ ?_
    refine WP.spec_bind (is_codeword.spec x hx.2) fun b hb ↦ ?_
    simp only [Spec.randomizer, run_bind, hR, ← hx.1]
    by_cases hT : (digitList x).sum = Spec.T
    · have hb : b = true := by rw [hb]; exact decide_eq_true hT
      rw [ite_eq_left hb, ite_eq_left hT, WP.spec_ok, run_pure]
      rfl
    · have hb : ¬ b = true := by rw [hb]; simpa using hT
      rw [ite_eq_right hb, ite_eq_right hT]
      refine WP.spec_bind (increment.spec r) fun r' hr' ↦ ?_
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun c' hc' ↦ ?_
      have hc' : c'.val = c.val + 1 := by simpa using hc'
      rw [← hc']
      refine ih r' c' (by omega) ?_
      rw [hr', hr, toNat_be, ← be_mod 20 (_ + 1), Nat.mod_add_mod, be_mod, hc', Nat.add_assoc]

end libxmss.Proofs.Wots
