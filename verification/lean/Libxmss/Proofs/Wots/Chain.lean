import Libxmss.Proofs.Hash
import Libxmss.Proofs.Wots.Bytes

/-!
# Chains

The Rust `chain` is the specification's, the secrets are the specification's, and the loops of
`leaf`, `open` and `leaf_from_values` write each chain's end over its own 20 bytes.
-/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.Wots

@[simp] theorem run_foldlM {α β : Type} (f : β → α → Perm β) (l : List α) (b : β) :
    run (l.foldlM f b) = l.foldl (fun b a ↦ run (f b a)) b := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => simp [List.foldlM_cons, ih]

/-- One more step at the start of a chain. -/
theorem run_chain_step (P : Bytes) (e i : ℕ) (v : Bytes) (s t : ℕ) (h : s < t) :
    run (Spec.chain P e i v s t) =
      run (Spec.chain P e i (run (Spec.th P (Spec.adrs Spec.CHAIN e i s) v)) (s + 1) t) := by
  simp only [Spec.chain, run_foldlM]
  rw [show t - s = (t - (s + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]

theorem run_chain_done (P : Bytes) (e i : ℕ) (v : Bytes) (s t : ℕ) (h : t ≤ s) :
    run (Spec.chain P e i v s t) = v := by
  simp only [Spec.chain, run_foldlM]
  rw [show t - s = 0 by omega, List.range'_zero, List.foldl_nil]

theorem chain_loop.spec (n : ℕ) (p : Array Std.U8 20#usize) (e : Std.U32) (i : Std.Usize)
    (stop : Std.U8) (value : Array Std.U8 20#usize) (j : Std.U8) (hi : i.val < 2 ^ 32)
    (h : stop.val - j.val = n) :
    wots.chain_loop p e i stop value j ⦃ r =>
      bytes r.val =
        run (Spec.chain (bytes p.val) e.val i.val (bytes value.val) j.val stop.val) ⦄ := by
  induction n generalizing value j with
  | zero =>
    have hj : ¬ j < stop := by scalar_tac
    rw [wots.chain_loop, ite_eq_right hj, WP.spec_ok, run_chain_done _ _ _ _ _ _ (by omega)]
  | succ n ih =>
    have hj : j < stop := by scalar_tac
    have hc : (UScalar.cast .U32 i).val = i.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using hi)
    have hd : (UScalar.cast .U32 j).val = j.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; scalar_tac)
    rw [wots.chain_loop, ite_eq_left hj]
    simp only [lift, bind_ok]
    refine WP.spec_bind (address.spec _ e _ _) fun a ha ↦ ?_
    refine WP.spec_bind (th.spec p a _) fun v hv ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun j' hj' ↦ ?_
    have hj' : j'.val = j.val + 1 := by simpa using hj'
    refine WP.spec_mono (ih v j' (by omega)) fun r hr ↦ ?_
    rw [hr, hv, ha, hc, hd, hj', run_chain_step _ _ _ (bytes value.val) j.val stop.val (by omega)]
    simp only [hash.CHAIN, Array.val_to_slice]
    rfl

/-- The value of chain `i` at position `stop`, from its value at `start`. -/
theorem chain.spec (p : Array Std.U8 20#usize) (e : Std.U32) (i : Std.Usize)
    (value : Array Std.U8 20#usize) (start stop : Std.U8) (hi : i.val < 2 ^ 32) :
    wots.chain p e i value start stop ⦃ r =>
      bytes r.val =
        run (Spec.chain (bytes p.val) e.val i.val (bytes value.val) start.val stop.val) ⦄ :=
  chain_loop.spec _ p e i stop value start hi rfl

/-- The 80 secrets are the chunks of the 1,600 bytes that the Rust derives. -/
theorem wots_secrets.spec (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize)
    (e : Std.U32) :
    wots.wots_secrets p seed e ⦃ r =>
      (List.range 80).map (chunk (bytes r.val)) =
        run (Spec.wotsSecrets (bytes p.val) (bytes seed.val) e.val) ⦄ := by
  rw [wots.wots_secrets]
  refine WP.spec_bind (address.spec _ e _ _) fun a ha ↦ ?_
  refine WP.spec_mono (secrets.spec _ p a seed) fun r hr ↦ ?_
  rw [← chunks_eq 80 _ (by simp), hr, ha]
  simp only [Spec.wotsSecrets, Spec.secrets, run_map, hash.WOTS_PRF]
  rfl

/-- The end of every iteration of the three loops: `v` goes over chunk `i`, and the loop goes on
from `i + 1`. -/
theorem store.spec {β : Type} (a : Array Std.U8 1600#usize) (i at_ stop : Std.Usize)
    (hi : i.val < 80) (hat : at_.val = i.val * 20) (hstop : stop.val = i.val * 20 + 20)
    (v : Array Std.U8 20#usize) (next : Array Std.U8 1600#usize → Std.Usize → Result β)
    (Q : β → Prop)
    (h : ∀ (a' : Array Std.U8 1600#usize) (i' : Std.Usize), i'.val = i.val + 1 →
      (∀ k < 80, chunk (bytes a'.val) k = if k = i.val then bytes v.val else chunk (bytes a.val) k) →
      next a' i' ⦃ r => Q r ⦄) :
    (do
      let (s1, back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a { start := at_, «end» := stop }
      let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 (Array.to_slice v)
      let i' ← i + 1#usize
      next (back s3) i') ⦃ r => Q r ⦄ := by
  refine WP.spec_bind (Array.index_mut_SliceIndexRangeUsizeSlice.step a _
    (by scalar_tac) (by scalar_tac)) fun ⟨s1, back⟩ hb ↦ ?_
  obtain ⟨-, hlen, hback⟩ := hb
  refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s1 _
    (by simp only [hlen]; simp; omega)) fun s3 hs3 ↦ ?_
  refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
  refine h _ i' (by simpa using hi') fun k hk ↦ ?_
  rw [hback, hs3, hat, ← bytes_chunk, chunk_setSlice 80 _ _ _ _ (by simp) (by simp) hi hk]
  split
  · rw [Array.val_to_slice]
  · rw [bytes_chunk]

/-- Reading chunk `i`. -/
theorem load.spec (a : Array Std.U8 1600#usize) (i at_ : Std.Usize) (hi : i.val < 80)
    (hat : at_.val = i.val * 20) :
    hash.hash_at (Array.to_slice a) at_ ⦃ r => bytes r.val = chunk (bytes a.val) i.val ⦄ := by
  refine WP.spec_mono (hash_at.spec _ at_ (by simp; omega)) fun r hr ↦ ?_
  rw [hr, ← bytes_chunk, hat, Array.val_to_slice]
  rfl

end libxmss.Proofs.Wots
