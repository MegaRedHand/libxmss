import Libxmss.Proofs.Sign
import Libxmss.Proofs.Signer.Keygen

/-! # The path that the signer reads from its cache

`write_path.spec`: with the levels above the leaves around `e` in the cache, `write_path` writes the
specification's path after the rest of the signature. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.SignVerify

open Keygen (node nodes nodes_length nodes_getD nodes_above)

/-! ### The specification's path, node by node -/

/-- The levels rebuilt from the leaves are the nodes of the tree. -/
theorem rebuilt_eq (P S : Bytes) (f c z : ℕ) (hz : z ≤ c) :
    rebuilt P (f * 2 ^ c) (nodes P S 0 (f * 2 ^ c) (2 ^ c)) z =
      nodes P S z (f * 2 ^ (c - z)) (2 ^ (c - z)) := by
  induction z with
  | zero => rfl
  | succ z ih =>
    have h1 : 2 ^ (c - z) = 2 * 2 ^ (c - (z + 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have h2 : f * 2 ^ c / 2 ^ (z + 1) = f * 2 ^ (c - (z + 1)) := by
      rw [Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 hz), Nat.pow_div hz (by decide)]
    rw [rebuilt, ih (by omega), nodes_length, h2]
    have h := nodes_above P S z (f * 2 ^ (c - (z + 1))) (2 ^ (c - (z + 1))) (2 ^ (c - z)) (by omega)
    rw [show 2 * (f * 2 ^ (c - (z + 1))) = f * 2 ^ (c - z) by rw [h1]; ring] at h
    rw [show 2 ^ (c - z) / 2 = 2 ^ (c - (z + 1)) by omega]
    exact h

/-- The node of level `z` in the path of leaf `e`. -/
def sibling (k : scheme.SecretKey) (e z : ℕ) : Bytes :=
  if z < min 10 k.b.val then node (bytes k.p.val) (bytes k.seed.val) z ((e / 2 ^ z) ^^^ 1)
  else ((k.upper.val.map level).getD (z - min 10 k.b.val) []).getD ((e / 2 ^ z) ^^^ 1) []

theorem run_path (k : scheme.SecretKey) (e : ℕ) :
    run (Spec.path (secretKey k) e) = (List.range 32).map (sibling k e) := by
  rw [Spec.path, run_bind, run_bind, run_pure, run_mapM]
  have hc : min CACHED (secretKey k).b = min 10 k.b.val := rfl
  simp only [hc]
  generalize hc' : min 10 k.b.val = c
  have hl : (List.range (2 ^ c)).map (fun j ↦
      run (Spec.wotsPk (secretKey k).P (secretKey k).S (e / 2 ^ c * 2 ^ c + j))) =
        nodes (bytes k.p.val) (bytes k.seed.val) 0 (e / 2 ^ c * 2 ^ c) (2 ^ c) := rfl
  have hm := run_merkle (bytes k.p.val) (e / 2 ^ c * 2 ^ c)
    (nodes (bytes k.p.val) (bytes k.seed.val) 0 (e / 2 ^ c * 2 ^ c) (2 ^ c)) c
  rw [hl, show (secretKey k).P = bytes k.p.val from rfl, hm]
  refine List.map_congr_left fun z _ ↦ ?_
  rw [sibling, hc']
  by_cases hz : z < c
  · obtain ⟨h1, h2⟩ := sibling_bounds e c z hz
    rw [ite_eq_left hz, ite_eq_left hz, Keygen.getD_map_range _ _ _ (by omega),
      rebuilt_eq _ _ _ _ _ hz.le]
    have h3 : e / 2 ^ c * 2 ^ c / 2 ^ z = e / 2 ^ c * 2 ^ (c - z) := by
      rw [Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 hz.le), Nat.pow_div hz.le (by decide)]
    rw [h3] at h1 h2 ⊢
    refine (nodes_getD _ _ _ _ _ _ h2).trans ?_
    rw [Nat.add_sub_cancel' h1]
  · rw [ite_eq_right hz, ite_eq_right hz]
    rfl

/-! ### Writing the path -/

/-- `out` starts with `pre` and the path's first `z` nodes. -/
def WrittenAt (pre : Bytes) (F : ℕ → Bytes) (out : Array Std.U8 2264#usize) (z : ℕ) : Prop :=
  bytes (out.val.take (1624 + z * 20)) = pre ++ ((List.range z).map F).flatten

/-- Writing `F z` at its place gives one more node. -/
theorem WrittenAt.succ {pre : Bytes} {F : ℕ → Bytes} {out out' : Array Std.U8 2264#usize} {z : ℕ}
    {x : Array Std.U8 20#usize} (h : WrittenAt pre F out z) (hz : z < 32) (hx : bytes x.val = F z)
    (ho : out'.val = out.val.setSlice! (1624 + z * 20) x.val) : WrittenAt pre F out' (z + 1) := by
  have hl : x.val.length = 20 := by simp
  have := take_setSlice out.val x.val (1624 + z * 20) (by simp; omega)
  rw [hl] at this
  rw [WrittenAt, ho, Nat.succ_mul, ← Nat.add_assoc, this, bytes_append, h, hx, List.range_succ,
    List.map_append, List.flatten_append, List.append_assoc]
  simp

/-- The first loop writes the nodes below level `c` from the cache. -/
theorem write_path_loop0.spec (pre P S : Bytes) (F : ℕ → Bytes)
    (t : Array (Array Std.U64 3#usize) 2048#usize) (e c : Std.U32) (hc : c.val ≤ 10)
    (ht : TreeHolds t P S c.val (e.val / 2 ^ c.val))
    (hF : ∀ z < c.val, F z = node P S z ((e.val / 2 ^ z) ^^^ 1)) (n : ℕ)
    (out : Array Std.U8 2264#usize) (z : Std.U32) (hn : z.val + n = c.val)
    (ho : WrittenAt pre F out z.val) :
    signer.write_path_loop0 t e out c 1624#usize z
      ⦃ r => r.2.val = c.val ∧ WrittenAt pre F r.1 c.val ⦄ := by
  induction n generalizing out z with
  | zero =>
    have hz : ¬ z < c := by scalar_tac
    have hzc : z.val = c.val := by omega
    rw [signer.write_path_loop0, ite_eq_right hz, WP.spec_ok]
    exact ⟨hzc, hzc ▸ ho⟩
  | succ n ih =>
    have hz : z < c := by scalar_tac
    have hzc : z.val < c.val := by omega
    obtain ⟨hb1, hb2⟩ := sibling_bounds e.val c.val z.val hzc
    rw [Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 hzc.le), Nat.pow_div hzc.le (by decide)] at hb1 hb2
    have he : e.val < 2 ^ 32 := by scalar_tac
    have hpow : 2 ^ (c.val - z.val) ≤ 2048 / 2 ^ z.val := by
      rw [show 2048 = 2 ^ 11 from rfl, Nat.pow_div (by omega) (by decide)]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hle : 2048 / 2 ^ z.val ≤ 2048 := Nat.div_le_self _ _
    have hm : 2 ^ 32 - 1 ≤ UScalar.max .Usize := by scalar_tac
    -- Also with a `usize` of 32 bits: level 0 starts at 0, the others have at most `2^31` nodes.
    have hsum : 2048 - 2048 / 2 ^ z.val + ((e.val / 2 ^ z.val) ^^^ 1) < 2 ^ 32 := by
      by_cases h0 : z.val = 0
      · rw [h0, Nat.pow_zero, Nat.div_one, Nat.div_one, Nat.sub_self, Nat.zero_add]
        exact Nat.xor_lt_two_pow he (by decide)
      · have h1 : e.val / 2 ^ z.val ≤ e.val / 2 := by
          refine Nat.div_le_div_left ?_ (by decide)
          simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ z.val by omega)
        have h2 : (e.val / 2 ^ z.val) ^^^ 1 < 2 ^ 31 :=
          Nat.xor_lt_two_pow (by omega) (by decide)
        omega
    rw [signer.write_path_loop0, ite_eq_left hz]
    simp only [lift, bind_ok, N_eq]
    refine WP.spec_bind (U32.ShiftRight_spec e c (by omega)) fun i hi ↦ ?_
    replace hi : i.val = e.val / 2 ^ c.val := by rw [hi.1, Nat.shiftRight_eq_div_pow]
    refine WP.spec_bind (U32.sub_spec hzc.le) fun i1 hi1 ↦ ?_
    replace hi1 : i1.val = c.val - z.val := by omega
    refine WP.spec_bind (U32.ShiftLeft_spec i i1 (by omega)) fun first hf ↦ ?_
    replace hf : first.val = e.val / 2 ^ c.val * 2 ^ (c.val - z.val) := by
      rw [hf.1, hi, hi1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      have : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
      omega
    refine WP.spec_bind (level_start.spec z (by omega)) fun i2 hi2 ↦ ?_
    refine WP.spec_bind (U32.ShiftRight_spec e z (by omega)) fun i3 hi3 ↦ ?_
    have hx : (UScalar.cast .Usize (i3 ^^^ 1#u32)).val = (e.val / 2 ^ z.val) ^^^ 1 := by
      rw [U32.cast_Usize_val_eq, UScalar.val_xor, hi3.1, Nat.shiftRight_eq_div_pow]; rfl
    have hcz : (UScalar.cast .Usize z).val = z.val := by simp
    have hcf : (UScalar.cast .Usize first).val = first.val := by simp
    refine WP.spec_bind (UScalar.add_spec (by
      rw [hi2, hx]
      exact (Nat.le_sub_one_of_lt hsum).trans hm)) fun i6 hi6 ↦ ?_
    rw [hi2, hx] at hi6
    refine WP.spec_bind (UScalar.sub_spec (by rw [hcf, hi6, hf]; omega)) fun i8 hi8 ↦ ?_
    replace hi8 : i8.val = 2048 - 2048 / 2 ^ z.val +
        (((e.val / 2 ^ z.val) ^^^ 1) - e.val / 2 ^ c.val * 2 ^ (c.val - z.val)) := by
      have := hi8.1
      rw [hcf, hi6, hf] at this
      omega
    refine WP.spec_bind (UScalar.mul_spec (by rw [hcz]; scalar_tac)) fun i10 hi10 ↦ ?_
    replace hi10 : i10.val = z.val * 20 := by rw [hi10, hcz, Nat.mul_comm]; rfl
    refine WP.spec_bind (UScalar.add_spec (x := 1624#usize) (y := i10) (by scalar_tac))
      fun a ha ↦ ?_
    replace ha : a.val = 1624 + z.val * 20 := by rw [ha, hi10]; rfl
    refine WP.spec_bind (UScalar.add_spec (x := a) (y := 20#usize) (by scalar_tac))
      fun i11 hi11 ↦ ?_
    refine WP.spec_bind (Array.index_mut_SliceIndexRangeUsizeSlice.step out _
      (by scalar_tac) (by scalar_tac)) fun (s, back) hs ↦ ?_
    obtain ⟨-, hs1, hs2⟩ := hs
    have htl : t.val.length = 2048 := by simp
    have hlt : i8.val < t.val.length := by omega
    refine WP.spec_bind (Array.index_usize_spec t i8 hlt) fun w hw ↦ ?_
    have hnode := ht z.val hzc.le _ hb2
    rw [← hi8, getElem!_pos t.val i8.val hlt, ← hw, Nat.add_sub_cancel' hb1, ← hF _ hzc] at hnode
    refine WP.spec_bind (hash_of.spec w _ hnode) fun x hx' ↦ ?_
    refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _
      (by rw [hs1, Array.length_to_slice]; scalar_tac)) fun s2 hs2' ↦ ?_
    subst hs2'
    refine WP.spec_bind (UScalar.add_spec (x := z) (y := 1#u32) (by scalar_tac)) fun z1 hz1 ↦ ?_
    replace hz1 : z1.val = z.val + 1 := by simpa using hz1
    refine ih _ z1 (by omega) ?_
    rw [hz1]
    refine ho.succ (x := x) (by omega) hx' ?_
    rw [hs2, Array.val_to_slice, ha]

/-- The second loop writes the nodes from level `z` up, read from the key. -/
theorem write_path_loop1.spec (pre : Bytes) (F : ℕ → Bytes)
    (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 20#usize))) (e c : Std.U32)
    (hv : ∀ z, c.val ≤ z → z < 32 → ∃ h : z - c.val < v.val.length,
      (e.val / 2 ^ z) ^^^ 1 < (v.val[z - c.val]).val.length)
    (hF : ∀ z, c.val ≤ z → z < 32 → F z = ((v.val.map level).getD (z - c.val) []).getD
      ((e.val / 2 ^ z) ^^^ 1) [])
    (n : ℕ) (out : Array Std.U8 2264#usize) (z : Std.U32) (hc : c.val ≤ z.val)
    (hn : z.val + n = 32) (ho : WrittenAt pre F out z.val) :
    signer.write_path_loop1 v e out c 1624#usize z ⦃ r => WrittenAt pre F r 32 ⦄ := by
  have hH : tree.HEIGHT = 32#u32 := by unfold tree.HEIGHT; rfl
  induction n generalizing out z with
  | zero =>
    have hz : ¬ z < 32#u32 := by scalar_tac
    have hz32 : z.val = 32 := by omega
    rw [signer.write_path_loop1, hH, ite_eq_right hz, WP.spec_ok]
    exact hz32 ▸ ho
  | succ n ih =>
    have hz : z < 32#u32 := by scalar_tac
    have hz32 : z.val < 32 := by omega
    obtain ⟨hv1, hv2⟩ := hv z.val hc hz32
    have hcz : (UScalar.cast .Usize z).val = z.val := by simp
    rw [signer.write_path_loop1, hH, ite_eq_left hz]
    simp only [lift, bind_ok, N_eq, alloc.vec.Vec.index_slice_index]
    refine WP.spec_bind (UScalar.sub_spec hc) fun i hi ↦ ?_
    replace hi : (UScalar.cast .Usize i).val = z.val - c.val := by
      rw [U32.cast_Usize_val_eq]; exact hi.1
    refine WP.spec_bind (alloc.vec.Vec.index_usize_spec v _ (by
      rw [hi, alloc.vec.Vec.length]; exact hv1)) fun v1 hv1' ↦ ?_
    replace hv1' : v1 = v.val[z.val - c.val] := by rw [hv1']; simp only [hi]
    refine WP.spec_bind (U32.ShiftRight_spec e z (by omega)) fun i2 hi2 ↦ ?_
    have hx : (UScalar.cast .Usize (i2 ^^^ 1#u32)).val = (e.val / 2 ^ z.val) ^^^ 1 := by
      rw [U32.cast_Usize_val_eq, UScalar.val_xor, hi2.1, Nat.shiftRight_eq_div_pow]; rfl
    refine WP.spec_bind (alloc.vec.Vec.index_usize_spec v1 _ (by
      rw [hx, alloc.vec.Vec.length, hv1']; exact hv2)) fun x hx' ↦ ?_
    refine WP.spec_bind (UScalar.mul_spec (by rw [hcz]; scalar_tac)) fun i10 hi10 ↦ ?_
    replace hi10 : i10.val = z.val * 20 := by rw [hi10, hcz, Nat.mul_comm]; rfl
    refine WP.spec_bind (UScalar.add_spec (x := 1624#usize) (y := i10) (by scalar_tac))
      fun a ha ↦ ?_
    replace ha : a.val = 1624 + z.val * 20 := by rw [ha, hi10]; rfl
    refine WP.spec_bind (UScalar.add_spec (x := a) (y := 20#usize) (by scalar_tac))
      fun i11 hi11 ↦ ?_
    refine WP.spec_bind (Array.index_mut_SliceIndexRangeUsizeSlice.step out _
      (by scalar_tac) (by scalar_tac)) fun (s, back) hs ↦ ?_
    obtain ⟨-, hs1, hs2⟩ := hs
    refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _
      (by rw [hs1, Array.length_to_slice]; scalar_tac)) fun s2 hs2' ↦ ?_
    subst hs2'
    refine WP.spec_bind (UScalar.add_spec (x := z) (y := 1#u32) (by scalar_tac)) fun z1 hz1 ↦ ?_
    replace hz1 : z1.val = z.val + 1 := by simpa using hz1
    refine ih _ z1 (by omega) (by omega) ?_
    rw [hz1]
    refine ho.succ (x := x) hz32 ?_ ?_
    · rw [hF _ hc hz32, List.getD_eq_getElem (l := v.val.map level) _ (by simpa using hv1),
        List.getElem_map, ← hv1', level, ← hx,
        List.getD_eq_getElem _ _ (by rw [List.length_map, hx, hv1']; exact hv2), List.getElem_map,
        hx']
    · rw [hs2, Array.val_to_slice, ha]

/-- A valid key holds the siblings from level `min 10 b` up of every leaf index below `2^b`. -/
theorem upper_holds (k : scheme.SecretKey) (hk : Valid k) (e : ℕ) (he : e < 2 ^ k.b.val) (z : ℕ)
    (h1 : min 10 k.b.val ≤ z) (h2 : z < 32) : ∃ h : z - min 10 k.b.val < k.upper.val.length,
      (e / 2 ^ z) ^^^ 1 < (k.upper.val[z - min 10 k.b.val]).val.length := by
  have hb := hk.b_le
  have h3 : z - min 10 k.b.val < k.upper.val.length := by rw [hk.levels]; omega
  refine ⟨h3, ?_⟩
  have hn := hk.nodes _ h3
  rw [show min 10 k.b.val + (z - min 10 k.b.val) = z by omega] at hn
  rw [hn, xor_one]
  by_cases hzb : z < k.b.val
  · rw [ite_eq_left hzb]
    have h4 : 2 ^ (k.b.val - z) * 2 ^ z = 2 ^ k.b.val := by rw [← Nat.pow_add]; congr 1; omega
    have h5 : e / 2 ^ z < 2 ^ (k.b.val - z) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, h4]; exact he)
    obtain ⟨d, hd⟩ : ∃ d, k.b.val - z = d + 1 := ⟨k.b.val - z - 1, by omega⟩
    rw [hd, Nat.pow_succ] at h5 ⊢
    generalize e / 2 ^ z = x at h5 ⊢
    generalize 2 ^ d = y at h5 ⊢
    clear * - h5
    split <;> omega
  · have h4 : e / 2 ^ z = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [ite_eq_right hzb, ite_eq_left h2, h4]
    decide

/-- `write_path` puts the specification's path after the first 1624 bytes. -/
theorem write_path.spec (k : scheme.SecretKey) (hk : Valid k) (e : Std.U32)
    (he : e.val < 2 ^ k.b.val) (t : Array (Array Std.U64 3#usize) 2048#usize)
    (ht : TreeHolds t (bytes k.p.val) (bytes k.seed.val) (min 10 k.b.val)
      (e.val / 2 ^ min 10 k.b.val)) (out : Array Std.U8 2264#usize) :
    signer.write_path k t e out ⦃ r => bytes r.val =
      bytes (out.val.take 1624) ++ (run (Spec.path (secretKey k) e.val)).flatten ⦄ := by
  rw [signer.write_path]
  refine WP.spec_bind (cached.spec k.b) fun c hc ↦ ?_
  rw [← hc] at ht
  simp only [VALUES_LEN_eq, N_eq, bind_ok,
    usize_add (a := 4#usize) (b := 20#usize) (c := 24#usize) (by simp),
    usize_add (a := 24#usize) (b := 1600#usize) (c := 1624#usize) (by simp)]
  refine WP.spec_bind (write_path_loop0.spec (bytes (out.val.take 1624)) _ _ (sibling k e.val) t e c
    (by omega) ht (fun z hz ↦ ite_eq_left (hc ▸ hz)) c.val out 0#u32 (by simp)
    (by simp [WrittenAt])) fun (out1, z) ⟨hz, ho⟩ ↦ ?_
  replace hz : z.val = c.val := hz
  refine WP.spec_mono (write_path_loop1.spec _ (sibling k e.val) k.upper e c
    (by rw [hc]; exact upper_holds k hk e.val he)
    (fun z h1 _ ↦ by rw [hc] at h1 ⊢; exact ite_eq_right (by omega)) (32 - c.val) out1 z (by omega)
    (by omega) (by rw [hz]; exact ho)) fun r hr ↦ ?_
  rwa [WrittenAt, List.take_of_length_le (by simp), ← run_path] at hr

end libxmss.Proofs.SignVerify
