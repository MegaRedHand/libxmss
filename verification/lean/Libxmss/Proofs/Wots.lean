import Libxmss.Proofs.Wots.Chain
import Libxmss.Proofs.Wots.Randomizer

/-!
# WOTS+C

The Rust one-time signature is the specification's: the leaf from the seed, the leaf from a
signature, the chain values that a signature opens, and the search for a randomizer.
-/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

/-! ### The three loops over the chains -/

namespace Wots

theorem lt_V {i : Std.Usize} : i < wots.V ↔ i.val < 80 := by
  simp only [wots.V]; scalar_tac

/-- The last position of a chain. -/
theorem last.spec : (wots.W - 1#u8 : Result Std.U8) ⦃ w => w.val = 3 ⦄ := by
  refine WP.spec_mono (UScalar.sub_spec (by simp [wots.W])) fun w hw ↦ ?_
  simpa [wots.W] using hw.1

/-- The byte offsets of chunk `i`. -/
theorem offset.spec (i : Std.Usize) (hi : i.val < 80) :
    i * hash.N ⦃ a => a.val = i.val * 20 ⦄ := by
  refine WP.spec_mono (UScalar.mul_spec (by simp only [hash.N]; scalar_tac)) fun a ha ↦ ?_
  simpa [hash.N] using ha

theorem offset_end.spec (a : Std.Usize) (i : ℕ) (hi : i < 80) (ha : a.val = i * 20) :
    a + hash.N ⦃ b => b.val = i * 20 + 20 ⦄ := by
  refine WP.spec_mono (UScalar.add_spec (by simp only [hash.N]; scalar_tac)) fun b hb ↦ ?_
  simpa [hash.N, ha] using hb

/-- An array whose chunk `i` was just computed, and the chunks from `i + 1` on are still to do. -/
theorem step_chunks {A A' R : ℕ → Bytes} {F : ℕ → Bytes} {i : ℕ} {v : Bytes} (hv : v = F i)
    (hA : ∀ k < 80, A' k = if k = i then v else A k)
    (hR : ∀ k < 80, R k = if k < i + 1 then A' k else F k) :
    ∀ k < 80, R k = if k < i then A k else F k := by
  intro k hk
  rw [hR k hk, hA k hk]
  by_cases h1 : k = i
  · subst h1; simp [hv]
  · by_cases h2 : k < i
    · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left h2]
    · rw [ite_eq_right (by omega), ite_eq_right h2]

/-- From chain `i` on, `leaf` replaces each start by its chain's end. -/
theorem leaf_loop.spec (n : ℕ) (p : Array Std.U8 20#usize) (e : Std.U32)
    (values : Array Std.U8 1600#usize) (i : Std.Usize) (h : i.val + n = 80) :
    wots.leaf_loop p e values i ⦃ r => ∀ k < 80,
      chunk (bytes r.val) k = if k < i.val then chunk (bytes values.val) k else
        run (Spec.chain (bytes p.val) e.val k (chunk (bytes values.val) k) 0 3) ⦄ := by
  induction n generalizing values i with
  | zero =>
    rw [wots.leaf_loop, ite_eq_right (by rw [lt_V]; omega), WP.spec_ok]
    intro k hk
    rw [ite_eq_left (by omega)]
  | succ n ih =>
    have hi : i.val < 80 := by omega
    rw [wots.leaf_loop, ite_eq_left (lt_V.2 hi)]
    simp only [lift, bind_ok]
    refine WP.spec_bind (offset.spec i hi) fun a ha ↦ ?_
    refine WP.spec_bind (load.spec values i a hi ha) fun s hs ↦ ?_
    refine WP.spec_bind last.spec fun w hw ↦ ?_
    refine WP.spec_bind (chain.spec p e i s 0#u8 w (by omega)) fun v hv ↦ ?_
    refine WP.spec_bind (offset_end.spec a i.val hi ha) fun b hb ↦ ?_
    refine store.spec values i a b hi ha hb v (wots.leaf_loop p e) _ fun values' i' hi' hA ↦ ?_
    refine WP.spec_mono (ih values' i' (by omega)) fun r hr ↦ ?_
    refine step_chunks (v := bytes v.val) (by rw [hv, hs, hw]; rfl) hA fun k hk ↦ ?_
    rw [hr k hk, hi']
    split
    · rfl
    · rw [hA k hk, ite_eq_right (by omega)]

/-- From chain `i` on, `open` replaces each start by the value at its digit. -/
theorem open_loop.spec (n : ℕ) (p : Array Std.U8 20#usize) (e : Std.U32)
    (x : Array Std.U8 80#usize) (values : Array Std.U8 1600#usize) (i : Std.Usize)
    (h : i.val + n = 80) :
    wots.open_loop p e x values i ⦃ r => ∀ k < 80,
      chunk (bytes r.val) k = if k < i.val then chunk (bytes values.val) k else
        run (Spec.chain (bytes p.val) e.val k (chunk (bytes values.val) k) 0
          ((digitList x).getD k 0)) ⦄ := by
  induction n generalizing values i with
  | zero =>
    rw [wots.open_loop, ite_eq_right (by rw [lt_V]; omega), WP.spec_ok]
    intro k hk
    rw [ite_eq_left (by omega)]
  | succ n ih =>
    have hi : i.val < 80 := by omega
    rw [wots.open_loop, ite_eq_left (lt_V.2 hi)]
    simp only [lift, bind_ok]
    refine WP.spec_bind (offset.spec i hi) fun a ha ↦ ?_
    refine WP.spec_bind (load.spec values i a hi ha) fun s hs ↦ ?_
    refine WP.spec_bind (Array.index_usize_spec x i (by simpa using hi)) fun d hd ↦ ?_
    refine WP.spec_bind (chain.spec p e i s 0#u8 d (by omega)) fun v hv ↦ ?_
    refine WP.spec_bind (offset_end.spec a i.val hi ha) fun b hb ↦ ?_
    refine store.spec values i a b hi ha hb v (wots.open_loop p e x) _ fun values' i' hi' hA ↦ ?_
    refine WP.spec_mono (ih values' i' (by omega)) fun r hr ↦ ?_
    refine step_chunks (v := bytes v.val) (by rw [hv, hs, hd, digitList_getD _ _ hi]; rfl) hA
      fun k hk ↦ ?_
    rw [hr k hk, hi']
    split
    · rfl
    · rw [hA k hk, ite_eq_right (by omega)]

/-- From chain `i` on, `leaf_from_values` writes the end of the chain through each value. -/
theorem leaf_from_values_loop.spec (n : ℕ) (p : Array Std.U8 20#usize) (e : Std.U32)
    (values : Array Std.U8 1600#usize) (x : Array Std.U8 80#usize)
    (ends : Array Std.U8 1600#usize) (i : Std.Usize) (h : i.val + n = 80) :
    wots.leaf_from_values_loop p e values x ends i ⦃ r => ∀ k < 80,
      chunk (bytes r.val) k = if k < i.val then chunk (bytes ends.val) k else
        run (Spec.chain (bytes p.val) e.val k (chunk (bytes values.val) k)
          ((digitList x).getD k 0) 3) ⦄ := by
  induction n generalizing ends i with
  | zero =>
    rw [wots.leaf_from_values_loop, ite_eq_right (by rw [lt_V]; omega), WP.spec_ok]
    intro k hk
    rw [ite_eq_left (by omega)]
  | succ n ih =>
    have hi : i.val < 80 := by omega
    rw [wots.leaf_from_values_loop, ite_eq_left (lt_V.2 hi)]
    simp only [lift, bind_ok]
    refine WP.spec_bind (offset.spec i hi) fun a ha ↦ ?_
    refine WP.spec_bind (load.spec values i a hi ha) fun s hs ↦ ?_
    refine WP.spec_bind (Array.index_usize_spec x i (by simpa using hi)) fun d hd ↦ ?_
    refine WP.spec_bind last.spec fun w hw ↦ ?_
    refine WP.spec_bind (chain.spec p e i s d w (by omega)) fun v hv ↦ ?_
    refine WP.spec_bind (offset_end.spec a i.val hi ha) fun b hb ↦ ?_
    refine store.spec ends i a b hi ha hb v (wots.leaf_from_values_loop p e values x) _
      fun ends' i' hi' hA ↦ ?_
    refine WP.spec_mono (ih ends' i' (by omega)) fun r hr ↦ ?_
    refine step_chunks (v := bytes v.val) (by rw [hv, hs, hw, hd, digitList_getD _ _ hi]) hA
      fun k hk ↦ ?_
    rw [hr k hk, hi']

/-- 1,600 bytes whose chunk `k` is `F k`. -/
theorem flatten_of_chunks (r : Array Std.U8 1600#usize) (F : ℕ → Bytes)
    (h : ∀ k < 80, chunk (bytes r.val) k = F k) :
    bytes r.val = ((List.range 80).map F).flatten := by
  rw [← flatten_chunk 80 (bytes r.val) (by simp)]
  exact congrArg _ (List.map_congr_left fun k hk ↦ h k (by simpa using hk))

end Wots

open Wots

/-! ### The functions -/

/-- The leaf from the seed is the specification's one-time public key. -/
theorem leaf.spec (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize) (e : Std.U32) :
    wots.leaf p seed e ⦃ r => bytes r.val = run (Spec.wotsPk (bytes p.val) (bytes seed.val) e.val) ⦄ := by
  rw [wots.leaf]
  refine WP.spec_bind (wots_secrets.spec p seed e) fun starts hs ↦ ?_
  refine WP.spec_bind (leaf_loop.spec 80 p e starts 0#usize (by simp)) fun ends he ↦ ?_
  refine WP.spec_bind (address.spec _ e _ _) fun a ha ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_mono (th.spec p a _) fun r hr ↦ ?_
  have he := flatten_of_chunks ends _ fun k hk ↦ (he k hk).trans (ite_eq_right (by simp))
  rw [hr, Array.val_to_slice, ha, he]
  simp only [Spec.wotsPk, run_bind, run_mapM, ← hs, zipIdx_map_range, List.map_map, hash.WOTS_PK]
  rfl

/-- The leaf from a signature's values is the specification's, `none` for the same digits. -/
theorem leaf_from_values.spec (p root : Array Std.U8 20#usize) (e : Std.U32)
    (m : Array Std.U8 40#usize) (r : Array Std.U8 20#usize) (values : Array Std.U8 1600#usize) :
    wots.leaf_from_values p root e m r values ⦃ o =>
      o.map (fun x ↦ bytes x.val) =
        run (Spec.wotsPkFromSig (bytes p.val) (bytes root.val) e.val (bytes m.val) (bytes r.val)
          (bytes values.val)) ⦄ := by
  rw [wots.leaf_from_values]
  refine WP.spec_bind (digits.spec p root e m r) fun x hx ↦ ?_
  refine WP.spec_bind (is_codeword.spec x hx.2) fun b hb ↦ ?_
  simp only [Spec.wotsPkFromSig, run_bind, ← hx.1]
  by_cases hT : (digitList x).sum = Spec.T
  · have hb : b = true := by rw [hb]; exact decide_eq_true hT
    rw [ite_eq_left hb, ite_eq_right (not_not.2 hT)]
    refine WP.spec_bind (leaf_from_values_loop.spec 80 p e values x _ 0#usize (by simp))
      fun ends he ↦ ?_
    refine WP.spec_bind (address.spec _ e _ _) fun a ha ↦ ?_
    simp only [lift, bind_ok]
    refine WP.spec_bind (th.spec p a _) fun l hl ↦ ?_
    have he := flatten_of_chunks ends _ fun k hk ↦ (he k hk).trans (ite_eq_right (by simp))
    rw [WP.spec_ok, Option.map_some, hl, Array.val_to_slice, ha, he]
    simp only [run_bind, run_map, run_mapM, chunks_eq 80 (bytes values.val) (by simp),
      zipIdx_map_range, List.map_map, hash.WOTS_PK]
    rfl
  · have hb : ¬ b = true := by rw [hb]; simpa using hT
    rw [ite_eq_right hb, ite_eq_left hT, WP.spec_ok, run_pure]
    rfl

/-- The opened values are the specification's chains, from the secrets to the digits. -/
theorem open.spec (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize) (e : Std.U32)
    (x : Array Std.U8 80#usize) :
    wots.open p seed e x ⦃ r =>
      bytes r.val = (run (do
        let starts ← Spec.wotsSecrets (bytes p.val) (bytes seed.val) e.val
        starts.zipIdx.mapM fun (start, i) ↦
          Spec.chain (bytes p.val) e.val i start 0 ((digitList x).getD i 0))).flatten ⦄ := by
  rw [wots.open]
  refine WP.spec_bind (wots_secrets.spec p seed e) fun starts hs ↦ ?_
  refine WP.spec_mono (open_loop.spec 80 p e x starts 0#usize (by simp)) fun r hr ↦ ?_
  rw [flatten_of_chunks r _ fun k hk ↦ (hr k hk).trans (ite_eq_right (by simp))]
  simp only [run_bind, run_mapM, ← hs, zipIdx_map_range, List.map_map]
  rfl

/-- The search returns the specification's randomizer and digits, `none` when it finds none. -/
theorem randomizer.spec (p root : Array Std.U8 20#usize) (e : Std.U32) (m : Array Std.U8 40#usize)
    (first : Array Std.U8 20#usize) :
    wots.randomizer p root e m first ⦃ o =>
      o.map (fun (r, x) ↦ (bytes r.val, digitList x)) =
        run (Spec.randomizer (bytes p.val) (bytes root.val) e.val (bytes m.val)
          (Spec.toNat (bytes first.val)) Spec.ATTEMPTS 0) ⦄ := by
  refine randomizer_loop.spec Spec.ATTEMPTS p root e m _ first 0#u64 ?_ ?_
  · rw [Spec.ATTEMPTS]; simp
  · have h := be_toNat (bytes first.val)
    rw [bytes_length, Array.length_eq] at h
    exact h.symm

end libxmss.Proofs
