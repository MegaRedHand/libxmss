import Libxmss.Proofs.Tree
import Libxmss.Proofs.Verify.Bytes

/-! # The authentication path

`path.spec`: for a valid key and a leaf index below `2^b`, the Rust `path` returns the
specification's path. The levels below `c = min 10 b` are rebuilt from the leaves, the others are
read from the key. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.SignVerify

/-! ### Writing into an array from left to right -/

/-- Writing `s` at `n` keeps the first `n` items and puts `s` after them. -/
theorem take_setSlice {α : Type} (l s : List α) (n : ℕ) (h : n + s.length ≤ l.length) :
    (l.setSlice! n s).take (n + s.length) = l.take n ++ s := by
  have h1 : min s.length (l.length - n) = s.length := by omega
  have h2 : (l.take n).length = n := by simp; omega
  simp only [List.setSlice!, h1, List.take_length]
  exact List.take_left' (by rw [List.length_append, h2])

/-- Four copies, one after the other, that fill a list. -/
theorem four_copies {α : Type} (l a b c d : List α) {i j n : ℕ} (hi : a.length = i)
    (hj : i + b.length = j) (hn : j + c.length = n) (hl : n + d.length = l.length) :
    (((l.setSlice! 0 a).setSlice! i b).setSlice! j c).setSlice! n d = a ++ b ++ c ++ d := by
  subst hi hj hn
  have h1 := take_setSlice l a 0 (by omega)
  rw [Nat.zero_add, List.take_zero, List.nil_append] at h1
  have h2 := take_setSlice (l.setSlice! 0 a) b a.length (by rw [List.length_setSlice!]; omega)
  rw [h1] at h2
  have h3 := take_setSlice ((l.setSlice! 0 a).setSlice! a.length b) c (a.length + b.length)
    (by simp only [List.length_setSlice!]; omega)
  rw [h2] at h3
  have h4 := take_setSlice (((l.setSlice! 0 a).setSlice! a.length b).setSlice!
    (a.length + b.length) c) d (a.length + b.length + c.length)
    (by simp only [List.length_setSlice!]; omega)
  rw [h3, List.take_of_length_le (by simp only [List.length_setSlice!]; omega)] at h4
  exact h4

/-- The first `z` hashes of `out` are `F 0`, ..., `F (z - 1)`. -/
def Written (F : ℕ → Bytes) (out : Array Std.U8 640#usize) (z : ℕ) : Prop :=
  bytes (out.val.take (z * 20)) = ((List.range z).map F).flatten

/-- Writing `F z` at its place gives one more hash. -/
theorem Written.succ {F : ℕ → Bytes} {out out' : Array Std.U8 640#usize} {z : ℕ}
    {x : Array Std.U8 20#usize} (h : Written F out z) (hz : z < 32) (hx : bytes x.val = F z)
    (ho : out'.val = out.val.setSlice! (z * 20) x.val) : Written F out' (z + 1) := by
  have hl : x.val.length = 20 := by simp
  have := take_setSlice out.val x.val (z * 20) (by simp; omega)
  rw [hl] at this
  rw [Written, ho, Nat.succ_mul, this, bytes_append, h, hx, List.range_succ, List.map_append,
    List.flatten_append]
  simp

/-- The place of level `z` in the path, in the code's arithmetic. -/
theorem place.spec (z : Std.U32) (hz : z.val < 32) :
    UScalar.cast .Usize z * 20#usize ⦃ i => i.val = z.val * 20 ⦄ := by
  have hc : (UScalar.cast .Usize z).val = z.val := by simp
  refine WP.spec_mono (UScalar.mul_spec (by rw [hc]; scalar_tac)) fun r hr ↦ ?_
  rw [hr, hc]; rfl

/-! ### The levels that the specification rebuilds -/

/-- Level `z` of the tree above `leaves`. -/
def rebuilt (P : Bytes) (first : ℕ) (leaves : List Bytes) : ℕ → List Bytes
  | 0 => leaves
  | z + 1 =>
    let low := rebuilt P first leaves z
    (List.range (low.length / 2)).map fun j ↦
      run (Spec.treeNode P (z + 1) (first / 2 ^ (z + 1) + j)
        (low.getD (2 * j) [] ++ low.getD (2 * j + 1) []))

/-- The specification's `merkle` computes these levels. -/
theorem run_merkle (P : Bytes) (first : ℕ) (leaves : List Bytes) (h : ℕ) :
    run (Spec.merkle (Spec.treeNode P) first h leaves)
      = (List.range (h + 1)).map (rebuilt P first leaves) := by
  induction h with
  | zero => simp [Spec.merkle, rebuilt]
  | succ h ih =>
    have hl : ((List.range (h + 1)).map (rebuilt P first leaves)).getLastD []
        = rebuilt P first leaves h := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat]
    rw [Spec.merkle, run_bind, ih, run_bind, run_pure, run_mapM, hl, List.range_succ (n := h + 1),
      List.map_append]
    rfl

/-- Each level has half the nodes of the one below. -/
theorem rebuilt_length (P : Bytes) (first : ℕ) (leaves : List Bytes) (c : ℕ)
    (hl : leaves.length = 2 ^ c) (z : ℕ) (hz : z ≤ c) :
    (rebuilt P first leaves z).length = 2 ^ (c - z) := by
  induction z with
  | zero => simpa [rebuilt] using hl
  | succ z ih =>
    rw [rebuilt, List.length_map, List.length_range, ih (by omega),
      show c - z = c - (z + 1) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]

/-! ### Indices -/

/-- The sibling of node `x`. -/
theorem xor_one (x : ℕ) : x ^^^ 1 = if x % 2 = 0 then x + 1 else x - 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [ite_eq_left h, Nat.xor_one_of_even (Nat.even_iff.2 h)]
  · rw [ite_eq_right (by omega), Nat.xor_one_of_odd (Nat.odd_iff.2 h)]

/-- Below level `c`, the sibling is among the nodes rebuilt, which start at `e / 2^c * 2^c`. -/
theorem sibling_bounds (e c z : ℕ) (hz : z < c) :
    e / 2 ^ c * 2 ^ c / 2 ^ z ≤ (e / 2 ^ z) ^^^ 1 ∧
      ((e / 2 ^ z) ^^^ 1) - e / 2 ^ c * 2 ^ c / 2 ^ z < 2 ^ (c - z) := by
  obtain ⟨d, rfl⟩ : ∃ d, c = z + (d + 1) := ⟨c - z - 1, by omega⟩
  have h1 : e / 2 ^ (z + (d + 1)) = e / 2 ^ z / (2 ^ d * 2) := by
    rw [Nat.pow_add, Nat.div_div_eq_div_mul, Nat.pow_succ]
  have h2 : e / 2 ^ (z + (d + 1)) * 2 ^ (z + (d + 1)) / 2 ^ z
      = e / 2 ^ (z + (d + 1)) * (2 ^ d * 2) := by
    rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ z), ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (by positivity)]
  rw [h2, h1, show z + (d + 1) - z = d + 1 by omega, Nat.pow_succ, xor_one]
  generalize e / 2 ^ z = x
  have hp : 0 < 2 ^ d := by positivity
  generalize 2 ^ d = k at *
  have h3 := Nat.div_add_mod x (k * 2)
  have h4 := Nat.mod_lt x (show 0 < k * 2 by omega)
  have h5 : k * 2 * (x / (k * 2)) = 2 * (k * (x / (k * 2))) := by ring
  have h6 : x / (k * 2) * (k * 2) = 2 * (k * (x / (k * 2))) := by ring
  rw [h6]
  rw [h5] at h3
  generalize k * (x / (k * 2)) = y at *
  split <;> omega

/-! ### The loops -/

/-- The first loop writes the siblings below level `c` and rebuilds the levels. -/
theorem path_loop0.spec (F : ℕ → Bytes) (p : Array Std.U8 20#usize) (e c first : Std.U32)
    (leaves : List Bytes) (hc : c.val ≤ 10) (hl : leaves.length = 2 ^ c.val)
    (hf : first.val = e.val / 2 ^ c.val * 2 ^ c.val)
    (hF : ∀ z < c.val, F z = (rebuilt (bytes p.val) first.val leaves z).getD
      (((e.val / 2 ^ z) ^^^ 1) - first.val / 2 ^ z) [])
    (n : ℕ) (out : Array Std.U8 640#usize) (l : alloc.vec.Vec (Array Std.U8 20#usize))
    (z : Std.U32) (hn : z.val + n = c.val)
    (hlv : level l = rebuilt (bytes p.val) first.val leaves z.val) (ho : Written F out z.val) :
    scheme.path_loop0 p e c first out l z
      ⦃ r => r.2.val = c.val ∧ Written F r.1 c.val ⦄ := by
  induction n generalizing out l z with
  | zero =>
    have hz : ¬ z < c := by scalar_tac
    have hzc : z.val = c.val := by omega
    rw [scheme.path_loop0, ite_eq_right hz, WP.spec_ok]
    exact ⟨hzc, hzc ▸ ho⟩
  | succ n ih =>
    have hz : z < c := by scalar_tac
    have hzc : z.val < c.val := by omega
    have hlen : l.val.length = 2 ^ (c.val - z.val) := by
      rw [← rebuilt_length _ first.val leaves c.val hl z.val (by omega), ← hlv, level,
        List.length_map]
    obtain ⟨hb1, hb2⟩ := sibling_bounds e.val c.val z.val hzc
    rw [← hf] at hb1 hb2
    rw [scheme.path_loop0, ite_eq_left hz]
    simp only [lift, bind_ok, N_eq, alloc.vec.Vec.index_slice_index]
    refine WP.spec_bind (U32.ShiftRight_spec e z (by omega)) fun i hi ↦ ?_
    replace hi : i.val = e.val / 2 ^ z.val := by rw [hi.1, Nat.shiftRight_eq_div_pow]
    refine WP.spec_bind (U32.ShiftRight_spec first z (by omega)) fun i2 hi2 ↦ ?_
    replace hi2 : i2.val = first.val / 2 ^ z.val := by rw [hi2.1, Nat.shiftRight_eq_div_pow]
    have hx : (i ^^^ 1#u32).val = (e.val / 2 ^ z.val) ^^^ 1 := by rw [UScalar.val_xor, hi]; rfl
    refine WP.spec_bind (UScalar.sub_spec (by rw [hx, hi2]; exact hb1)) fun i3 hi3 ↦ ?_
    replace hi3 : (UScalar.cast .Usize i3).val
        = ((e.val / 2 ^ z.val) ^^^ 1) - first.val / 2 ^ z.val := by
      rw [U32.cast_Usize_val_eq, ← hx, ← hi2]; exact hi3.1
    refine WP.spec_bind (alloc.vec.Vec.index_usize_spec l _ (by
      rw [hi3, alloc.vec.Vec.length, hlen]; exact hb2)) fun x hx' ↦ ?_
    refine WP.spec_bind (place.spec z (by omega)) fun a ha ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (x := a) (y := 20#usize) (by scalar_tac)) fun i6 hi6 ↦ ?_
    refine WP.spec_bind (Array.index_mut_SliceIndexRangeUsizeSlice.step out _
      (by scalar_tac) (by scalar_tac)) fun (s, back) hs ↦ ?_
    obtain ⟨-, hs1, hs2⟩ := hs
    refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _
      (by rw [hs1, Array.length_to_slice]; scalar_tac)) fun s2 hs2' ↦ ?_
    subst hs2'
    refine WP.spec_bind (UScalar.add_spec (x := z) (y := 1#u32) (by scalar_tac)) fun z1 hz1 ↦ ?_
    replace hz1 : z1.val = z.val + 1 := by simpa using hz1
    refine WP.spec_bind (U32.ShiftRight_spec first z1 (by omega)) fun i7 hi7 ↦ ?_
    replace hi7 : i7.val = first.val / 2 ^ (z.val + 1) := by
      rw [hi7.1, Nat.shiftRight_eq_div_pow, hz1]
    have hlow : (alloc.vec.Vec.deref l).val = l.val := by simp [alloc.vec.Vec.deref]
    have hbound : i7.val + (alloc.vec.Vec.deref l).length / 2 ≤ 2 ^ 32 := by
      have h1 : first.val < 2 ^ 32 := by scalar_tac
      have h2 : first.val / 2 ^ (z.val + 1) ≤ first.val / 2 :=
        Nat.div_le_div_left (by rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := z.val); omega)
          (by decide)
      have h3 : 2 ^ (c.val - z.val) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Slice.length, hlow, hlen, hi7]
      omega
    refine WP.spec_bind (level_above.spec p z1 i7 _ hbound) fun l1 hl1 ↦ ?_
    refine ih _ l1 z1 (by omega) ?_ ?_
    · rw [hl1, run_mapM, hz1, rebuilt, ← hlv, hi7]
      simp only [hlow]
      rfl
    · rw [hz1]
      refine ho.succ (x := x) (by omega) ?_ ?_
      · rw [hF _ hzc, ← hlv, level, hx', List.getD_eq_getElem _ _ (by
          rw [List.length_map, hlen]; exact hb2), List.getElem_map]
        simp only [hi3]
      · rw [hs2, Array.val_to_slice, ha]

/-- The second loop writes the siblings from level `z` up, read from the key. -/
theorem path_loop1.spec (F : ℕ → Bytes)
    (v : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 20#usize))) (e c : Std.U32) (hv : ∀ z, c.val ≤ z → z < 32 → ∃ h : z - c.val < v.val.length,
      (e.val / 2 ^ z) ^^^ 1 < (v.val[z - c.val]).val.length)
    (hF : ∀ z, c.val ≤ z → z < 32 → F z = ((v.val.map level).getD (z - c.val) []).getD
      ((e.val / 2 ^ z) ^^^ 1) [])
    (n : ℕ) (out : Array Std.U8 640#usize) (z : Std.U32) (hc : c.val ≤ z.val)
    (hn : z.val + n = 32) (ho : Written F out z.val) :
    scheme.path_loop1 v e c out z ⦃ r => Written F r 32 ⦄ := by
  have hH : tree.HEIGHT = 32#u32 := by unfold tree.HEIGHT; rfl
  induction n generalizing out z with
  | zero =>
    have hz : ¬ z < 32#u32 := by scalar_tac
    have hz32 : z.val = 32 := by omega
    rw [scheme.path_loop1, hH, ite_eq_right hz, WP.spec_ok]
    exact hz32 ▸ ho
  | succ n ih =>
    have hz : z < 32#u32 := by scalar_tac
    have hz32 : z.val < 32 := by omega
    obtain ⟨hv1, hv2⟩ := hv z.val hc hz32
    rw [scheme.path_loop1, hH, ite_eq_left hz]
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
    refine WP.spec_bind (place.spec z hz32) fun a ha ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (x := a) (y := 20#usize) (by scalar_tac)) fun i6 hi6 ↦ ?_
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

/-! ### The path -/

/-- The level from which the key keeps the tree. -/
theorem cached.spec (b : Std.U32) : scheme.cached b ⦃ c => c.val = min 10 b.val ⦄ := by
  have h : scheme.CACHED = 10#u32 := by unfold scheme.CACHED; rfl
  rw [scheme.cached, h]
  split <;> rw [WP.spec_ok] <;> scalar_tac

/-- For a valid key, `path` returns the specification's path of every leaf index it holds. -/
theorem path.spec (k : scheme.SecretKey) (hk : Valid k) (e : Std.U32)
    (he : e.val < 2 ^ k.b.val) :
    scheme.path k e ⦃ r =>
      bytes r.val = (run (Spec.path (secretKey k) e.val)).flatten ⦄ := by
  have hb := hk.b_le
  have he32 : e.val < 2 ^ 32 := by scalar_tac
  rw [scheme.path]
  refine WP.spec_bind (cached.spec k.b) fun c hc ↦ ?_
  have hc10 : c.val ≤ 10 := by omega
  have hcb : c.val ≤ k.b.val := by omega
  refine WP.spec_bind (U32.ShiftRight_spec e c (by omega)) fun i hi ↦ ?_
  refine WP.spec_bind (U32.ShiftLeft_spec i c (by omega)) fun first hf ↦ ?_
  replace hf : first.val = e.val / 2 ^ c.val * 2 ^ c.val := by
    rw [hf.1, hi.1, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by scalar_tac)
  refine WP.spec_bind (U32.ShiftLeft_spec 1#u32 c (by omega)) fun i1 hi1 ↦ ?_
  replace hi1 : i1.val = 2 ^ c.val := by
    have h1 : 2 ^ c.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hc10
    rw [hi1.1, Nat.shiftLeft_eq, show (1#u32 : Std.U32).val = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt]
    scalar_tac
  have hfit : first.val + i1.val ≤ 2 ^ 32 := by
    have h1 : 2 ^ (32 - c.val) * 2 ^ c.val = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
    have h2 : e.val / 2 ^ c.val < 2 ^ (32 - c.val) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, h1]; exact he32)
    rw [hf, hi1, ← h1, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ h2
  refine WP.spec_bind (leaves.spec k.p k.seed first i1 hfit) fun l hl ↦ ?_
  let lv := rebuilt (bytes k.p.val) first.val (level l)
  let F (z : ℕ) : Bytes :=
    if z < c.val then (lv z).getD (((e.val / 2 ^ z) ^^^ 1) - first.val / 2 ^ z) []
    else ((k.upper.val.map level).getD (z - c.val) []).getD ((e.val / 2 ^ z) ^^^ 1) []
  have hlen : (level l).length = 2 ^ c.val := by
    rw [hl, run_mapM, List.length_map, List.length_range, hi1]
  refine WP.spec_bind (path_loop0.spec F k.p e c first (level l) hc10 hlen hf
    (fun z hz ↦ ite_eq_left hz) c.val _ l 0#u32 (by simp) rfl (by simp [Written, bytes]))
    fun (out, z) ⟨hz, ho⟩ ↦ ?_
  replace hz : z.val = c.val := hz
  refine WP.spec_mono (path_loop1.spec F k.upper e c (fun z h1 h2 ↦ ?_)
    (fun z h1 _ ↦ ite_eq_right (by omega)) (32 - c.val) out z (by omega) (by omega)
    (by rw [hz]; exact ho)) fun r hr ↦ ?_
  · have h3 : z - c.val < k.upper.val.length := by rw [hk.levels]; omega
    refine ⟨h3, ?_⟩
    have hn := hk.nodes _ h3
    rw [show min 10 k.b.val + (z - c.val) = z by omega] at hn
    rw [hn, xor_one]
    by_cases hzb : z < k.b.val
    · rw [ite_eq_left hzb]
      have h4 : 2 ^ (k.b.val - z) * 2 ^ z = 2 ^ k.b.val := by rw [← Nat.pow_add]; congr 1; omega
      have h5 : e.val / 2 ^ z < 2 ^ (k.b.val - z) :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, h4]; exact he)
      obtain ⟨d, hd⟩ : ∃ d, k.b.val - z = d + 1 := ⟨k.b.val - z - 1, by omega⟩
      rw [hd, Nat.pow_succ] at h5 ⊢
      generalize e.val / 2 ^ z = x at h5 ⊢
      generalize 2 ^ d = y at h5 ⊢
      clear * - h5
      split <;> omega
    · have h4 : e.val / 2 ^ z = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [ite_eq_right hzb, ite_eq_left h2, h4]
      decide
  · have h640 : r.val.take (32 * 20) = r.val := List.take_of_length_le (by simp)
    rw [Written, h640] at hr
    rw [hr, Spec.path, run_bind, run_bind, run_pure]
    have hc' : min CACHED (secretKey k).b = c.val := hc.symm
    have hl' : run ((List.range (2 ^ c.val)).mapM fun j ↦
        Spec.wotsPk (secretKey k).P (secretKey k).S (e.val / 2 ^ c.val * 2 ^ c.val + j))
          = level l := by rw [hl, hi1, hf]; rfl
    simp only [hc']
    rw [hl', ← hf]
    have hm := run_merkle (bytes k.p.val) first.val (level l) c.val
    rw [show (secretKey k).P = bytes k.p.val from rfl, hm]
    refine congrArg List.flatten (List.map_congr_left fun z _ ↦ ?_)
    by_cases hz : z < c.val
    · simp only [F, lv]
      rw [ite_eq_left hz, ite_eq_left hz,
        List.getD_eq_getElem (l := (List.range (c.val + 1)).map _) _ (by simp; omega),
        List.getElem_map, List.getElem_range]
      rfl
    · simp only [F]
      rw [ite_eq_right hz, ite_eq_right hz]
      rfl

end libxmss.Proofs.SignVerify
