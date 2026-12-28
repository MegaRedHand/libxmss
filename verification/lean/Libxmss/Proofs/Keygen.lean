import Libxmss.Proofs.Keygen.Upper
import Libxmss.Proofs.Keygen.Values

/-! # Key generation is the specification's -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

namespace Keygen

/-- A Rust key has the shape of a key whose levels are the specification's. -/
theorem valid (k : scheme.SecretKey) (P S : Bytes) (hb : k.b.val ≤ 32)
    (hu : k.upper.val.map level = upper P S k.b.val (min 10 k.b.val)) : Valid k := by
  have hc : min 10 k.b.val ≤ k.b.val := Nat.min_le_right _ _
  have hl : k.upper.val.length = 33 - min 10 k.b.val := by
    rw [← upper_length P S _ _ hc hb, ← hu, List.length_map]
  refine ⟨hb, hl, fun i h ↦ ?_⟩
  have hw := upper_width P S _ _ i hc hb (hl ▸ h)
  rw [← hu, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
    Option.map_some, Option.getD_some, level_length] at hw
  exact hw

/-- The last level that the Rust key generation keeps is the root alone. -/
theorem root_level (P S : Bytes) (b : ℕ) (hb : b ≤ 32) :
    (upper P S b (min 10 b)).getD (32 - min 10 b) [] =
      [((upper P S b 0).getD 32 []).getD 0 []] := by
  have hc : min 10 b ≤ b := Nat.min_le_right _ _
  have h : (upper P S b (min 10 b)).getD (32 - min 10 b) [] = (upper P S b 0).getD 32 [] := by
    rw [← upper_drop P S b _ hc, List.getD_eq_getElem?_getD, List.getElem?_drop,
      List.getD_eq_getElem?_getD, show min 10 b + (32 - min 10 b) = 32 by omega]
  have hw := upper_width P S b 0 32 (Nat.zero_le _) hb (by omega)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hw
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hw
  rw [h, hx]
  rfl

end Keygen

open Keygen in
/-- The key made from the nodes of level `min 10 b` is the specification's. -/
theorem assemble.spec (seed : Array Std.U8 32#usize) (b : Std.U32) (hb : b.val ≤ 32)
    (p : Array Std.U8 20#usize) (prf : Array Std.U8 32#usize)
    (hv : scheme.key_values seed b = ok (p, prf)) (l : alloc.vec.Vec (Array Std.U8 20#usize))
    (hl : level l = nodes (bytes p.val) (bytes seed.val) (min 10 b.val) 0
      (2 ^ (b.val - min 10 b.val))) :
    scheme.assemble seed b p prf l ⦃ pk sk => Valid sk ∧
      (bytes pk.val, secretKey sk) =
        run (Spec.keygen (bytes seed.val) ⟨b.val, by simp [Spec.H]; omega⟩) ⦄ := by
  have hN : hash.N.val = 20 := by simp [hash.N]
  have hv' := key_values.spec seed b hb
  rw [hv, WP.spec_ok] at hv'
  obtain ⟨hp, hprf⟩ := hv'
  rw [scheme.assemble, tree.HEIGHT]
  refine WP.spec_bind (upper_levels.spec p seed b hb l hl) fun u hu ↦ ?_
  refine WP.spec_bind (cached.spec b) fun c hc ↦ ?_
  refine WP.spec_bind (U32.sub_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
  have hi1 : i1.val = 32 - min 10 b.val := by rw [← hc]; exact hi1.1
  simp only [lift, bind_ok]
  have hi2 : (UScalar.cast .Usize i1).val = 32 - min 10 b.val := by
    rw [U32.cast_Usize_val_eq, hi1]
  have hlen : u.val.length = 33 - min 10 b.val := by
    rw [← upper_length (bytes p.val) (bytes seed.val) _ _ (Nat.min_le_right 10 b.val) hb, ← hu,
      List.length_map]
  have hlt : (UScalar.cast .Usize i1).val < u.val.length := by rw [hi2, hlen]; omega
  refine WP.spec_bind (Pₘ := fun v ↦ v = u.val[(UScalar.cast .Usize i1).val]) (by
    rw [alloc.vec.Vec.index_slice_index]
    exact alloc.vec.Vec.index_usize_spec u _ hlt) fun v hv ↦ ?_
  have hroot := root_level (bytes p.val) (bytes seed.val) b.val hb
  rw [← hu, ← hi2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
    Option.map_some, Option.getD_some, ← hv] at hroot
  refine WP.spec_bind (head.spec v _ hroot) fun root hr ↦ ?_
  refine WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice _ _ (by scalar_tac)) ?_
  rintro ⟨s, back⟩ ⟨-, hs, hback⟩
  refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by
    rw [hs, hN]; simp [Array.to_slice])) fun s2 hs2 ↦ ?_
  refine WP.spec_bind (Array.index_mut_SliceIndexRangeFromUsizeSlice _ _ (by scalar_tac)) ?_
  rintro ⟨s3, back1⟩ ⟨-, hs3, hback1⟩
  refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by
    rw [hs3, hN]; simp [Array.to_slice])) fun s5 hs5 ↦ ?_
  rw [WP.spec_ok]
  refine ⟨valid _ (bytes p.val) (bytes seed.val) hb hu, ?_⟩
  have hpub : (back1 s5).val = p.val ++ root.val := by
    rw [hback1, hback, hN, hs2, hs5]
    simp only [Array.to_slice, Slice.from_val]
    exact setSlice_halves _ _ _ (by simp) (by simp) (by simp)
  rw [run_keygen]
  simp only [← hp, ← hprf, hpub, bytes_append, hr, secretKey, hu]

open Keygen in
/-- `keygen` returns on every seed and `b`: the specification's keys if `b ≤ 32`, `None` above. -/
theorem keygen.spec (seed : Array Std.U8 32#usize) (b : Std.U32) :
    scheme.keygen seed b ⦃ o =>
      if h : b.val ≤ 32 then
        ∃ pk sk, o = some (pk, sk) ∧ Valid sk ∧
          (bytes pk.val, secretKey sk) = run (Spec.keygen (bytes seed.val) ⟨b.val, by simp [Spec.H]; omega⟩)
      else o = none ⦄ := by
  rw [scheme.keygen, scheme.make_key, tree.HEIGHT]
  by_cases hb : b.val ≤ 32
  · have hgt : ¬ b > 32#u32 := by scalar_tac
    rw [ite_eq_right hgt]
    simp only [dite_eq_left hb]
    obtain ⟨⟨p, prf⟩, hv, -⟩ := exists_ok (key_values.spec seed b hb)
    rw [hv, bind_ok]
    refine WP.spec_bind (kept_level.spec p seed b hb) fun l hl ↦ ?_
    refine WP.spec_bind (assemble.spec seed b hb p prf hv l hl) ?_
    rintro ⟨pk, sk⟩ h
    rw [WP.spec_ok]
    exact ⟨pk, sk, rfl, h⟩
  · have hgt : b > 32#u32 := by scalar_tac
    rw [ite_eq_left hgt, WP.spec_ok]
    simp only [dite_eq_right hb]

end libxmss.Proofs
