import Libxmss.Proofs.Keygen.Nodes

/-! # The public parameter, the randomizer's secret and the bytes of the public key -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.Keygen

/-- The bytes that the Rust key generation hashes first. -/
theorem tag_eq : bytes [108#u8, 101#u8, 97#u8, 110#u8, 88#u8, 77#u8, 83#u8, 83#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] = Spec.TAG ++ List.replicate 4 0 ++ Spec.be 4 0 := by
  decide +kernel

/-- The Rust public parameter and randomizer's secret are the specification's. -/
theorem key_values.spec (seed : Array Std.U8 32#usize) (b : Std.U32) (hb : b.val ≤ 32) :
    scheme.key_values seed b ⦃ p prf =>
      let o := run (Spec.shake256 (Spec.TAG ++ List.replicate 4 0 ++ Spec.be 4 0 ++
        Spec.be 4 (2 ^ b.val - 1) ++ Spec.adrs Spec.KEYS ++ bytes seed.val) 52)
      bytes p.val = o.take 20 ∧ bytes prf.val = o.drop 20 ⦄ := by
  have hN : hash.N.val = 20 := by simp [hash.N]
  have h32 : 2 ^ b.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hb
  have h0 := Nat.two_pow_pos b.val
  have hslice : ∀ {n : Std.Usize} (a : Array Std.U8 n), (Array.to_slice a).val = a.val := by
    intro n a; simp [Array.to_slice]
  rw [scheme.key_values]
  refine WP.spec_bind (U64.ShiftLeft_spec 1#u64 b (by scalar_tac)) fun i hi ↦ ?_
  have hi : i.val = 2 ^ b.val := by
    rw [hi.1, Nat.shiftLeft_eq, U64.size, U64.numBits]
    simp only [UScalarTy.numBits]
    rw [show (1#u64).val = 1 from rfl, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  refine WP.spec_bind (U64.sub_spec (by rw [hi]; exact h0)) fun i1 hi1 ↦ ?_
  have hi1 : i1.val = 2 ^ b.val - 1 := by
    have h1 : (1#u64).val = 1 := rfl
    omega
  have hlast : (UScalar.cast .U32 i1).val = 2 ^ b.val - 1 := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 i1 (by simp only [UScalarTy.numBits]; omega),
      hi1]
  simp only [lift, bind_ok, Array.to_slice_mut]
  refine WP.spec_bind Sponge.new.spec fun s0 h0 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h0) fun s1 h1 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h1) fun s2 h2 ↦ ?_
  refine WP.spec_bind (address.spec _ _ _ _) fun a ha ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h2) fun s3 h3 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h3) fun s4 h4 ↦ ?_
  have hk : Spec.adrs hash.KEYS.val (0#u32).val (0#u32).val (0#u32).val = Spec.adrs Spec.KEYS := by
    rw [hash.KEYS]; rfl
  simp only [hslice, Array.make_val] at h4
  rw [tag_eq, to_be_bytes.spec, hlast, ha, hk, List.nil_append] at h4
  refine WP.spec_bind (Sponge.shake256.spec 52#usize _ _ h4) fun o ho ↦ ?_
  have hol : o.val.length = 52 := by simp
  refine WP.spec_bind (Usize.add_spec (by rw [hN]; scalar_tac)) fun i2 hi2 ↦ ?_
  have hi2 : i2.val = 52 := by rw [hi2, hN]; rfl
  refine WP.spec_bind (Array.index_SliceIndexRangeUsizeSlice.step o _ (by scalar_tac)
    (by scalar_tac)) fun x hx ↦ ?_
  refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by
    rw [hx.2, hi2, hN]; simp [Array.to_slice])) fun y hy ↦ ?_
  refine WP.spec_bind (hash_at.spec _ 0#usize (by simp [Array.to_slice])) fun q hq ↦ ?_
  rw [WP.spec_ok]
  have hyv : y.val = o.val.drop 20 := by
    rw [hy, hx.1, hi2, hN, List.slice, List.take_of_length_le (by simp)]
  rw [show (52#usize).val = 52 from rfl] at ho
  refine ⟨?_, ?_⟩
  · rw [hq, hslice, ← ho]
    simp [bytes, List.map_take]
  · rw [Array.from_slice_val _ _ (by rw [hyv]; simp), hyv, ← ho]
    simp [bytes, List.map_drop]

/-- Writing `p` and `r` over the two halves of an array gives `p`, then `r`. -/
theorem setSlice_halves {α : Type} (x p r : List α) (hx : x.length = 40) (hp : p.length = 20)
    (hr : r.length = 20) : (x.setSlice! 0 p).setSlice! 20 r = p ++ r := by
  have h1 : x.setSlice! 0 p = p ++ x.drop 20 := by simp [List.setSlice!, hx, hp]
  rw [h1]
  simp [List.setSlice!, hx, hp, hr]

end libxmss.Proofs.Keygen
