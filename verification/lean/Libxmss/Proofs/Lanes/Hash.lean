import Libxmss.Proofs.Lanes.Hash.Absorb
import Libxmss.Proofs.Lanes.Hash.Chain
import Libxmss.Proofs.Lanes.Hash.Loads
import Libxmss.Proofs.Lanes.Hash.Message
import Libxmss.Proofs.Lanes.Hash.Node
import Libxmss.Proofs.Lanes.Hash.Secrets
import Libxmss.Proofs.Lanes.Hash.Take
import Libxmss.Proofs.Lanes.Permute

/-! # The hashes of the engine, lane by lane

The files in `Hash/` prove what the words of each padded input are. Here the permutation comes in.
-/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec libxmss.Proofs.Hash

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- Lane `k` of `r` holds the first 20 bytes of the digest whose last block is in lane `k` of `a`. -/
def Hashed (a : Array S 25#usize) (r : Array S 3#usize) : Prop :=
  ∀ k < K.width, ∀ d : Bytes, Keccak.keccakF1600 (K.state a k) = absorbed 0x01 d →
    K.Holds r k ((run (Spec.keccak256 d)).take 20)

/-- The hash value in the first row of the permutation. -/
private theorem first_row.spec (a : Array S 25#usize) (b : Array S 5#usize)
    (hb : ∀ k < K.width, ∀ i < 5,
      K.lane b.val[i]! k = Keccak.lane (Keccak.keccakF1600 (K.state a k)) i) :
    (do
      let x ← Array.index_usize b 0#usize
      let y ← Array.index_usize b 1#usize
      let z ← Array.index_usize b 2#usize
      let t ← lanes.low_half L z
      ok (Array.make 3#usize [x, y, t])) ⦃ r => Hashed K a r ⦄ := by
  simp (disch := simp) only [bind_ok, index_eq]
  refine WP.spec_bind (low_half.spec K _) fun t ht ↦ ?_
  rw [WP.spec_ok]
  intro k hk d hd
  have hb := hb k hk
  rw [hd] at hb
  have h2 := ht k hk
  rw [show K.lane b.val[(2#usize).val]! k = _ from hb 2 (by decide)] at h2
  rw [K.holds_make, h2]
  have := keccak_value d
  rw [← hb 0 (by decide), ← hb 1 (by decide)] at this
  exact this

theorem hash.spec (a : Array S 25#usize) : lanes.hash L a ⦃ r => Hashed K a r ⦄ :=
  WP.spec_bind (permute_first.spec K a) (first_row.spec K a)

theorem hash_of_many.spec (a : Array S 25#usize) : lanes.hash_of_many L a ⦃ r => Hashed K a r ⦄ :=
  WP.spec_bind (permute_first_of_many.spec K a) (first_row.spec K a)

theorem run_th (P a x : Bytes) :
    run (Spec.th P a x) = (run (Spec.keccak256 (P ++ a ++ x))).take 20 := by
  rw [Spec.th, run_map]; rfl

/-- `r` is one step of a chain after `v`, in every lane. The addresses' fields are `field`s below `2^32`. -/
def OneStep (p v : Array S 3#usize) (e i j : S) (r : Array S 3#usize) : Prop :=
  ∀ k < K.width, ∀ (P x : Bytes) (e' i' j' : ℕ),
    e' < 2 ^ 32 → i' < 2 ^ 32 → j' < 2 ^ 32 → K.Holds p k P → K.Holds v k x →
    K.lane e k = field e' → K.lane i k = field i' → K.lane j k = field j' →
    K.Holds r k (run (Spec.th P (Spec.adrs Spec.CHAIN e' i' j') x))

/-- Whoever hashes the block of a chain step makes the step. -/
theorem chain_hash.spec (p v : Array S 3#usize) (e i j : S) :
    lanes.chain_block L p e i j v ⦃ a => ∀ r, Hashed K a r → OneStep K p v e i j r ⦄ := by
  refine WP.spec_mono (chain_block.spec K p v e i j) fun a ha r hr ↦ ?_
  intro k hk P x e' i' j' _ _ _ hP hx he hi hj
  rw [run_th]
  refine hr k hk _ (absorbed_block K a k 0x01 _ ?_ (ha k hk P x e' i' j' hP hx he hi hj))
  simp only [List.length_append, hP.length, hx.length, adrs_length]
  decide

theorem chain_step.spec (p v : Array S 3#usize) (e i j : S) :
    lanes.chain_step L p e i j v ⦃ r => OneStep K p v e i j r ⦄ :=
  WP.spec_bind (chain_hash.spec K p v e i j) fun a ha ↦ WP.spec_mono (hash.spec K a) ha

/-- Nodes of level `z`, one in every lane. -/
theorem lanes_nodes.spec (p left right : Array S 3#usize) (z : Std.U32) (j : S) :
    lanes.nodes L p z j left right ⦃ r => ∀ k < K.width, ∀ (P x y : Bytes) (j' : ℕ),
      j' < 2 ^ 32 → K.Holds p k P → K.Holds left k x → K.Holds right k y → K.lane j k = field j' →
      K.Holds r k (run (Spec.treeNode P z.val j' (x ++ y))) ⦄ := by
  refine nodes_block K p left right z j _ fun a ha ↦ ?_
  refine WP.spec_mono (hash.spec K a) fun r hr k hk P x y j' _ hP hx hy hj ↦ ?_
  rw [Spec.treeNode, run_th]
  refine hr k hk _ (absorbed_block K a k 0x01 _ ?_ (ha k hk P x y j' hP hx hy hj))
  simp only [List.length_append, hP.length, hx.length, hy.length, adrs_length]
  decide

/-- The blocks from `b` on, `n` of them before the last, are absorbed in every lane. -/
theorem hash_leaf_loop.spec (m : Array S 221#usize) (n : ℕ) :
    ∀ (a : Array S 25#usize) (b : Std.Usize), b.val + n = 12 →
    lanes.hash_leaf_loop L m a b ⦃ r => ∀ k < K.width, ∀ d Z : Bytes, d.length = 1642 →
      (∀ q < 221, K.lane m.val[q]! k = Keccak.littleEndianLane (d ++ Z) q) →
      run (Keccak.absorbWith Model.queryPermutation 0x01 0 (K.state r k) (d.drop 1632)) =
        run (Keccak.absorbWith Model.queryPermutation 0x01 n (K.state a k)
          (d.drop (136 * b.val))) ⦄ := by
  induction n with
  | zero =>
    intro a b hb
    rw [lanes.hash_leaf_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    intro k _ d Z _ _
    rw [show 136 * b.val = 1632 by omega]
  | succ n ih =>
    intro a b hb
    rw [lanes.hash_leaf_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (absorb_words K m b (by omega) a) fun a1 h1 ↦ ?_
    refine WP.spec_bind (permute.spec K a1) fun a2 h2 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun b' hb' ↦ ?_
    replace hb' : b'.val = b.val + 1 := hb'
    refine WP.spec_mono (ih a2 b' (by omega)) fun r hr k hk d Z hd hm ↦ ?_
    have e : K.state a1 k = _ := h1 k hk ((d.drop (136 * b.val)).take 136) fun j hj ↦ by
      rw [hm _ (by omega), leaf_block d Z hd _ j (by omega) hj]
    rw [hr k hk d Z hd hm, h2 k hk, e, Keccak.absorbWith, run_bind, Keccak.absorbBlockWith,
      run_query, List.drop_drop, hb', Nat.mul_succ]
    rfl

theorem hash_leaf.spec (m : Array S 221#usize) :
    lanes.hash_leaf L m ⦃ r => ∀ k < K.width, ∀ (P : Bytes) (e' : ℕ) (ends : List Bytes),
      ends.length = 80 → Filled K m k P e' ends →
      K.Holds r k (run (Spec.th P (Spec.adrs Spec.WOTS_PK e') ends.flatten)) ⦄ := by
  unfold lanes.hash_leaf
  refine WP.spec_bind (K.splat _) fun zero hzero ↦ ?_
  refine WP.spec_bind (hash_leaf_loop.spec K m 12 _ 0#usize rfl) fun a ha ↦ ?_
  refine WP.spec_bind (absorb_words K m 12#usize (by decide) a) fun a1 h1 ↦ ?_
  refine WP.spec_mono (hash.spec K a1) fun r hr k hk P e' ends hends hf ↦ ?_
  rw [run_th]
  refine hr k hk _ ?_
  rw [filled_iff, hends] at hf
  generalize P ++ Spec.adrs Spec.WOTS_PK e' ++ ends.flatten = d at *
  have e0 : d ++ List.replicate (20 * (80 - 80)) 0 ++ [0x01] ++ List.replicate 124 0 ++ [0x80] =
      d ++ (0x01 :: (List.replicate 124 0 ++ [0x80])) := by simp
  rw [e0] at hf
  obtain ⟨hl, hm⟩ := hf
  have hd : d.length = 1642 := by
    rw [List.length_append, List.length_cons, List.length_append, List.length_replicate,
      List.length_singleton] at hl
    omega
  have e1 : K.state a1 k = _ := h1 k hk (Keccak.padBlock 0x01 (d.drop 1632)) fun j hj ↦ by
    rw [← leaf_last d hd j]
    exact hm _ (by simp; omega)
  have h := ha k hk d _ hd hm
  rw [Keccak.absorbWith, Keccak.absorbBlockWith, run_query] at h
  rw [e1, absorbed, hd]
  refine Eq.trans h ?_
  have e2 : K.state (Array.repeat 25#usize zero) k = Vector.replicate 25 0 := by
    refine Vector.ext fun i hi ↦ ?_
    rw [Lawful.state, Vector.getElem_ofFn, Vector.getElem_replicate, Array.repeat_val,
      getElem!_pos _ i (by simpa using hi), List.getElem_replicate, hzero k hk]
    rfl
  rw [e2]
  rfl

/-- The state after each permutation goes to the output, one block after the other. -/
theorem secrets_loop.spec (n : ℕ) : ∀ (a : Array S 25#usize) (out : Array S 204#usize)
    (b : Std.Usize), b.val + n = 12 →
    lanes.secrets_loop L a out b ⦃ r => ∀ k < K.width, ∀ s : Model.KeccakState,
      K.state a k = Keccak.keccakF1600^[b.val] s →
      (∀ q < 17 * b.val, K.lane out.val[q]! k =
        Keccak.lane (Keccak.keccakF1600^[q / 17 + 1] s) (q % 17)) →
      ∀ q < 204, K.lane r.val[q]! k =
        Keccak.lane (Keccak.keccakF1600^[q / 17 + 1] s) (q % 17) ⦄ := by
  induction n with
  | zero =>
    intro a out b hb
    rw [lanes.secrets_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    intro k _ s _ ho q hq
    exact ho q (by omega)
  | succ n ih =>
    intro a out b hb
    rw [lanes.secrets_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (permute.spec K a) fun a1 h1 ↦ ?_
    refine WP.spec_bind (squeeze_loop_words a1 b (by omega) out 17 out 0#usize rfl fun q _ ↦ by
      rw [ite_eq_right (by simp)]) fun out1 ho1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun b' hb' ↦ ?_
    replace hb' : b'.val = b.val + 1 := hb'
    refine WP.spec_mono (ih a1 out1 b' (by omega)) fun r hr k hk s hs ho ↦ ?_
    have hs1 : K.state a1 k = Keccak.keccakF1600^[b.val + 1] s := by
      rw [h1 k hk, hs, Function.iterate_succ_apply']
    refine hr k hk s (hb' ▸ hs1) fun q hq ↦ ?_
    rw [ho1 q (by omega)]
    by_cases h : 17 * b.val ≤ q ∧ q < 17 * b.val + 17
    · rw [ite_eq_left h, show q / 17 = b.val by omega, ← hs1, Lawful.state,
        lane_ofFn K a1 k _ (by omega), show q % 17 = q - 17 * b.val by omega]
    · rw [ite_eq_right h]
      exact ho q (by omega)

/-- The chain secrets of the keys in the lanes, taken out one by one. -/
theorem lanes_secrets.spec (p : Array Std.U64 3#usize) (P : Bytes) (hp : Holds p P)
    (seed : Array Std.U8 32#usize) (e : S) :
    (do let s ← lanes.seed_words seed; lanes.secrets L p s e) ⦃ s => ∀ i : Std.Usize, i.val < 80 →
      lanes.take L s i ⦃ v => ∀ k < K.width, ∀ e' < 2 ^ 32, K.lane e k = field e' →
        K.Holds v k ((run (Spec.wotsSecrets P (bytes seed.val) e')).getD i.val []) ⦄ ⦄ := by
  have hs : (bytes seed.val).length = 32 := by simp
  refine WP.spec_bind (seed_words.spec seed) fun s hseed ↦ ?_
  refine secrets_block K p P hp (bytes seed.val) hs s hseed e _ fun a out ha ↦ ?_
  refine WP.spec_mono (secrets_loop.spec K 12 a out 0#usize rfl) fun r hr i hi ↦ ?_
  refine WP.spec_mono (take.spec K r i hi) fun v hv k hk e' _ he ↦ ?_
  have hd : (P ++ Spec.adrs Spec.WOTS_PRF e' ++ bytes seed.val).length < 136 := by
    simp only [List.length_append, hp.length, hs, adrs_length]
    decide
  have h0 := absorbed_block K a k 0x1f _ hd (ha k hk e' he)
  have hrun : run (Spec.wotsSecrets P (bytes seed.val) e') = (List.range 80).map
      (Wots.chunk ((List.range 1600).map
        (outByte (absorbed 0x1f (P ++ Spec.adrs Spec.WOTS_PRF e' ++ bytes seed.val))))) := by
    rw [Spec.wotsSecrets, Spec.secrets, run_map, run_shake256]
    exact Wots.chunks_eq 80 _ (by simp [Spec.V, Spec.N])
  rw [hrun, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  refine hv k hk _ (by simp) fun q hq ↦ ?_
  rw [hr k hk (K.state a k) rfl (fun q hq ↦ by simp at hq) q (by omega),
    Function.iterate_succ_apply, ← output_lane _ _ _ (by omega)]
  exact congrArg (fun s ↦ Keccak.lane (Keccak.keccakF1600^[q / 17] s) (q % 17)) h0

end libxmss.Proofs
