import Libxmss.Proofs.Lanes.Search.Words
import Libxmss.Proofs.Wots.Digits

/-! # The sum of the digits, eight bytes at a time

`digit_sums` adds the four digits of each byte of a word in place. The words' sums fit their bytes,
and a multiplication adds the eight bytes. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Keccak

namespace libxmss.Proofs.Search

open Hash Wots

/-- The sum of the four digits of a byte. -/
def byteSum (b : ℕ) : ℕ := b / 64 % 4 + b / 16 % 4 + b / 4 % 4 + b % 4

/-- The byte `m`, `n` times. -/
def mask (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 256 * mask m n + m

/-- The sums of the digits of the `n` low bytes of `x`, each in its byte. -/
def packed : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => 256 * packed n (x / 256) + byteSum (x % 256)

/-- `&` goes byte by byte. -/
theorem and_bytes (q b m c : ℕ) (hb : b < 256) (hc : c < 256) :
    (256 * q + b) &&& (256 * m + c) = 256 * (q &&& m) + (b &&& c) := by
  have h : b &&& c < 256 := lt_of_le_of_lt Nat.and_le_left hb
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and, show 256 = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hc, Nat.testBit_two_pow_mul_add _ h]
  split <;> simp

/-- The first step on one byte, whatever the two bits `t` that a shift brings in. -/
theorem pairs_byte : ∀ b < 256, ∀ t < 4,
    (b &&& 0x33) + ((64 * t + b / 4) &&& 0x33) =
      16 * (b / 64 % 4 + b / 16 % 4) + (b / 4 % 4 + b % 4) := by
  decide +kernel

/-- The second step on one byte. -/
theorem sums_byte : ∀ b < 103, ∀ t < 16,
    (b &&& 0x0f) + ((16 * t + b / 16) &&& 0x0f) = b % 16 + b / 16 := by
  decide +kernel

/-- The number after the first step. -/
def pairs : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => 256 * pairs n (x / 256) +
      (16 * (x % 256 / 64 % 4 + x % 256 / 16 % 4) + (x % 256 / 4 % 4 + x % 256 % 4))

theorem pairs_eq (n x : ℕ) :
    (x &&& mask 0x33 n) + ((x / 4) &&& mask 0x33 n) = pairs n x := by
  induction n generalizing x with
  | zero => simp [mask, pairs]
  | succ n ih =>
    have hb : x % 256 < 256 := Nat.mod_lt _ (by decide)
    have h1 : x = 256 * (x / 256) + x % 256 := by omega
    have h2 : x / 4 = 256 * (x / 256 / 4) + (64 * (x / 256 % 4) + x % 256 / 4) := by omega
    have e1 := and_bytes (x / 256) (x % 256) (mask 0x33 n) 0x33 hb (by decide)
    have e2 := and_bytes (x / 256 / 4) (64 * (x / 256 % 4) + x % 256 / 4) (mask 0x33 n) 0x33
      (by omega) (by decide)
    rw [← h1] at e1
    rw [← h2] at e2
    have e3 := pairs_byte (x % 256) hb (x / 256 % 4) (Nat.mod_lt _ (by decide))
    have e4 := ih (x / 256)
    rw [mask, pairs, e1, e2]
    omega

theorem sums_eq (n x : ℕ) :
    (pairs n x &&& mask 0x0f n) + ((pairs n x / 16) &&& mask 0x0f n) = packed n x := by
  induction n generalizing x with
  | zero => simp [mask, pairs, packed]
  | succ n ih =>
    rw [pairs]
    generalize hq : pairs n (x / 256) = q
    generalize hb : 16 * (x % 256 / 64 % 4 + x % 256 / 16 % 4) +
      (x % 256 / 4 % 4 + x % 256 % 4) = b
    have hb' : b < 103 := by omega
    have h2 : (256 * q + b) / 16 = 256 * (q / 16) + (16 * (q % 16) + b / 16) := by omega
    have e3 := sums_byte b hb' (q % 16) (Nat.mod_lt _ (by decide))
    have e4 := ih (x / 256)
    rw [hq] at e4
    rw [mask, packed, h2, and_bytes _ _ _ _ (by omega) (by decide),
      and_bytes _ _ _ _ (by omega) (by decide), byteSum]
    omega

theorem pairs_lt (n x : ℕ) : pairs n x < 256 ^ n := by
  induction n generalizing x with
  | zero => simp [pairs]
  | succ n ih => have := ih (x / 256); rw [pairs, pow_succ]; omega

theorem byteSum_le (b : ℕ) : byteSum b ≤ 12 := by unfold byteSum; omega

theorem packed_le (n x : ℕ) : packed n x ≤ 12 * mask 1 n := by
  induction n generalizing x with
  | zero => simp [packed]
  | succ n ih =>
    have := ih (x / 256); have := byteSum_le (x % 256); rw [packed, mask]; omega

/-- `digit_sums` adds the digits of each byte. -/
theorem digit_sums.spec (x : Std.U64) : lanes.digit_sums x ⦃ r => r.val = packed 8 x.val ⦄ := by
  have m3 : (3689348814741910323#u64).val = mask 0x33 8 := by decide
  have mf : (1085102592571150095#u64).val = mask 0x0f 8 := by decide
  have h8 := pairs_lt 8 x.val
  have hp := packed_le 8 x.val
  have h1 : mask 1 8 = 72340172838076673 := by decide
  rw [lanes.digit_sums]
  simp only [lift, bind_ok]
  refine WP.spec_bind (U64.ShiftRight_IScalar_spec x 2#i32 (by simp) (by simp)) fun i1 hi1 ↦ ?_
  have hi1 : i1.val = x.val / 4 := by
    rw [hi1.1, show (2#i32).toNat = 2 by decide, Nat.shiftRight_eq_div_pow]
  have hs := pairs_eq 8 x.val
  refine WP.spec_bind (U64.add_spec (by
    rw [UScalar.val_and, UScalar.val_and, m3, hi1, hs]; scalar_tac)) fun q hq ↦ ?_
  rw [UScalar.val_and, UScalar.val_and, m3, hi1, hs] at hq
  refine WP.spec_bind (U64.ShiftRight_IScalar_spec q 4#i32 (by simp) (by simp)) fun i4 hi4 ↦ ?_
  have hi4 : i4.val = q.val / 16 := by
    rw [hi4.1, show (4#i32).toNat = 4 by decide, Nat.shiftRight_eq_div_pow]
  have ht := sums_eq 8 x.val
  rw [← hq] at ht
  refine WP.spec_mono (U64.add_spec (by
    rw [UScalar.val_and, UScalar.val_and, mf, hi4, ht]; scalar_tac)) fun r hr ↦ ?_
  rw [hr, UScalar.val_and, UScalar.val_and, mf, hi4, ht]

/-- The sum of the digits of the bytes `l`. -/
def bytesSum (l : Bytes) : ℕ := (l.map fun b ↦ byteSum b.toNat).sum

/-- Eight numbers, one in each byte, times `0x0101…`: their sum, if below
256, is in the top byte. -/
theorem mul_shift_eight (a b c d e f g h : ℕ)
    (hs : a + b + c + d + e + f + g + h < 256) :
    (a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * h))))))) *
      72340172838076673 % 2 ^ 64 / 2 ^ 56 = a + b + c + d + e + f + g + h := by
  have hm : (a + 256 * (b + 256 * (c + 256 * (d + 256 * (e + 256 * (f + 256 * (g + 256 * h))))))) *
      72340172838076673 = 2 ^ 64 * ((b + c + d + e + f + g + h) + 256 * ((c + d + e + f + g + h) +
        256 * ((d + e + f + g + h) + 256 * ((e + f + g + h) + 256 * ((f + g + h) + 256 * ((g + h) +
          256 * h)))))) + (2 ^ 56 * (a + b + c + d + e + f + g + h) + (a + 256 * ((a + b) + 256 *
        ((a + b + c) + 256 * ((a + b + c + d) + 256 * ((a + b + c + d + e) + 256 *
          ((a + b + c + d + e + f) + 256 * (a + b + c + d + e + f + g)))))))) := by ring
  rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt (by omega), Nat.add_zero]

/-- The multiplication by `0x0101…` adds the bytes in the top one. -/
theorem mul_shift (x y z : ℕ) (hz : z < 2 ^ 32) :
    (packed 8 x + packed 8 y + packed 8 z) * mask 1 8 % 2 ^ 64 / 2 ^ 56 =
    bytesSum ((be 8 x).reverse ++ (be 8 y).reverse ++ (be 8 z).reverse) := by
  have key : ∀ n x, bytesSum (be n x).reverse =
      ((List.range n).map fun k ↦ byteSum (x / 256 ^ k % 256)).sum := fun n x ↦ by
    simp [bytesSum, be, Function.comp_def]
  have hsum : ∀ a b : Bytes, bytesSum (a ++ b) = bytesSum a + bytesSum b := fun a b ↦ by
    simp [bytesSum]
  have hp : ∀ x, ∃ a : ℕ → ℕ, (∀ k, a k ≤ 12 ∧ a k = byteSum (x / 256 ^ k % 256)) ∧
      packed 8 x = a 0 + 256 * (a 1 + 256 * (a 2 +
      256 * (a 3 + 256 * (a 4 + 256 * (a 5 + 256 * (a 6 + 256 * a 7)))))) ∧
      bytesSum (be 8 x).reverse = a 0 + a 1 + a 2 + a 3 + a 4 + a 5 + a 6 + a 7 := fun x ↦ by
    refine ⟨fun k ↦ byteSum (x / 256 ^ k % 256), fun k ↦ ⟨byteSum_le _, rfl⟩, ?_, ?_⟩
    · simp only [packed, Nat.div_div_eq_div_mul, pow_zero, Nat.div_one, pow_one]
      norm_num
      ring
    · rw [key]; simp [List.range_succ]; ring
  obtain ⟨a, ha, ea, sa⟩ := hp x
  obtain ⟨b, hb, eb, sb⟩ := hp y
  obtain ⟨c, hc, ec, sc⟩ := hp z
  rw [hsum, hsum, sa, sb, sc, ea, eb, ec, show mask 1 8 = 72340172838076673 by decide]
  have h0 : ∀ k, 4 ≤ k → c k = 0 := fun k hk ↦ by
    have : z < 256 ^ k := hz.trans_le (Nat.pow_le_pow_right (by decide : 256 > 0) hk)
    rw [(hc k).2, Nat.div_eq_of_lt this]
    rfl
  have e := mul_shift_eight (a 0 + b 0 + c 0) (a 1 + b 1 + c 1) (a 2 + b 2 + c 2)
    (a 3 + b 3 + c 3) (a 4 + b 4 + c 4) (a 5 + b 5 + c 5) (a 6 + b 6 + c 6) (a 7 + b 7 + c 7) (by
    have a0 := (ha 0).1; have a1 := (ha 1).1; have a2 := (ha 2).1; have a3 := (ha 3).1
    have a4 := (ha 4).1; have a5 := (ha 5).1; have a6 := (ha 6).1; have a7 := (ha 7).1
    have b0 := (hb 0).1; have b1 := (hb 1).1; have b2 := (hb 2).1; have b3 := (hb 3).1
    have b4 := (hb 4).1; have b5 := (hb 5).1; have b6 := (hb 6).1; have b7 := (hb 7).1
    have c0 := (hc 0).1; have c1 := (hc 1).1; have c2 := (hc 2).1; have c3 := (hc 3).1
    have c4 := h0 4 le_rfl; have c5 := h0 5 (by decide); have c6 := h0 6 (by decide)
    have c7 := h0 7 (by decide)
    omega)
  refine Eq.trans ?_ (e.trans (by ring))
  congr 3
  ring

/-- The digits of the bytes `l`, four in each, add up to their sums. -/
theorem sum_digits (n : ℕ) (l : Bytes) (hl : l.length = n) :
    ((List.range (4 * n)).map (digit l)).sum = bytesSum l := by
  have key : ∀ m ≤ n, ((List.range (4 * m)).map (digit l)).sum = bytesSum (l.take m) := by
    intro m hm
    induction m with
    | zero => simp [bytesSum]
    | succ m ih =>
      have hd : ∀ j < 4, digit l (4 * m + j) = (l.getD m 0).toNat / 4 ^ (3 - j) % 4 := by
        intro j hj
        rw [digit, show (4 * m + j) / 4 = m by omega, show (4 * m + j) % 4 = j by omega]
      have h0 := hd 0 (by decide)
      rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring]
      simp only [List.range_succ, List.map_append, List.sum_append, ih (by omega),
        List.map_singleton, List.sum_singleton, Nat.add_assoc, hd 1 (by decide),
        hd 2 (by decide), hd 3 (by decide)]
      rw [Nat.add_zero] at h0
      rw [h0, List.take_succ_eq_append_getElem (by omega : m < l.length), bytesSum, bytesSum,
        List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, byteSum,
        List.getD_eq_getElem _ _ (by omega)]
      norm_num
      ring
  have := key n le_rfl
  rwa [List.take_of_length_le (by omega)] at this

/-- `digit_sum` is the sum of the 80 digits of the digest that the words hold. -/
theorem digit_sum.spec (w : Array Std.U64 3#usize) (h : Bytes) (hw : Holds w h) :
    lanes.digit_sum w ⦃ r => r.val = ((List.range 80).map (digit h)).sum ⦄ := by
  have hm : mask 1 8 = 72340172838076673 := by decide
  rw [lanes.digit_sum]
  refine WP.spec_bind (Array.index_usize_spec w 0#usize (by simp)) fun x hx ↦ ?_
  refine WP.spec_bind (digit_sums.spec x) fun a ha ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec w 1#usize (by simp)) fun y hy ↦ ?_
  refine WP.spec_bind (digit_sums.spec y) fun b hb ↦ ?_
  have pa := packed_le 8 x.val
  have pb := packed_le 8 y.val
  refine WP.spec_bind (U64.add_spec (by rw [ha, hb]; scalar_tac)) fun ab hab ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec w 2#usize (by simp)) fun z hz ↦ ?_
  refine WP.spec_bind (digit_sums.spec z) fun c hc ↦ ?_
  have pc := packed_le 8 z.val
  refine WP.spec_bind (U64.add_spec (by rw [hab, ha, hb, hc]; scalar_tac)) fun s hs ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_mono (U64.ShiftRight_IScalar_spec _ 56#i32 (by simp) (by simp)) fun r hr ↦ ?_
  have hmul : (core.num.U64.wrapping_mul s 72340172838076673#u64).val =
      s.val * mask 1 8 % 2 ^ 64 := by
    rw [hm]; simp [U64.size, U64.numBits]
  have hz2 : z.val < 2 ^ 32 := by
    have := hw.2
    rwa [getElem!_pos w.val 2 (by simp), show w.val[2] = z from hz.symm] at this
  rw [hr.1, hmul, show (56#i32).toNat = 56 by decide, Nat.shiftRight_eq_div_pow, hs, hab, ha,
    hb, hc, mul_shift _ _ _ hz2]
  have hlen : h.length = 20 := by rw [hw.1]; simp [valueBytes]
  have hsum : ∀ a b : Bytes, bytesSum (a ++ b) = bytesSum a + bytesSum b := fun a b ↦ by
    simp [bytesSum]
  have e0 : bytesSum (List.replicate 4 0) = 0 := by decide
  have ex : w.val[0]! = x := by rw [hx, getElem!_pos w.val 0 (by simp)]; rfl
  have ey : w.val[1]! = y := by rw [hy, getElem!_pos w.val 1 (by simp)]; rfl
  have ez : w.val[2]! = z := by rw [hz, getElem!_pos w.val 2 (by simp)]; rfl
  obtain ⟨hw1, hw2⟩ := hw
  rw [ez] at hw2
  rw [ex, ey, ez] at hw1
  have e4 := congrArg bytesSum (wordBytes_take_append (word z) hw2)
  rw [hsum, e0, Nat.add_zero] at e4
  rw [show 80 = 4 * 20 from rfl, sum_digits 20 h hlen, hw1, valueBytes]
  simp only [← word_toNat, ← wordBytes_eq, hsum, e4]

end libxmss.Proofs.Search
