import Libxmss.Proofs.Keygen.Nodes
import Libxmss.Proofs.Lanes.Arrays

/-! # The leaves in the lanes are the specification's -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

open Keygen (node)

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

include K in
theorem whole_chain_loop.spec (n : ℕ) (e : S) (p : Array S 3#usize) (chain : S)
    (v : Array S 3#usize) (j : Std.U32) (h : j.val + n = 3) :
    lanes.whole_chain_loop L e p chain v j ⦃ r => ∀ k < K.width, ∀ (P x : Bytes) (e' i' : ℕ),
      e' < 2 ^ 32 → i' < 2 ^ 32 → K.Holds p k P → K.Holds v k x → K.lane e k = field e' →
      K.lane chain k = field i' → K.Holds r k (run (Spec.chain P e' i' x j.val 3)) ⦄ := by
  induction n generalizing v j with
  | zero =>
    rw [lanes.whole_chain_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    intro k hk P x e' i' he hi hp hv hle hli
    rwa [Wots.run_chain_done _ _ _ _ _ _ (by omega)]
  | succ n ih =>
    rw [lanes.whole_chain_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (swap.spec j) fun i hi ↦ ?_
    refine WP.spec_bind (K.splat i) fun t ht ↦ ?_
    refine WP.spec_bind (chain_step.spec K p v e chain t) fun v1 hv1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun j1 hj1 ↦ ?_
    have hj1 : j1.val = j.val + 1 := by simpa using hj1
    refine WP.spec_mono (ih v1 j1 (by omega)) fun r hr ↦ ?_
    intro k hk P x e' i' he hi' hp hv hle hli
    rw [Wots.run_chain_step _ _ _ _ _ _ (by omega : j.val < 3), ← hj1]
    exact hr k hk P _ e' i' he hi' hp (hv1 k hk P x e' i' j.val he hi' (by omega) hp hv hle hli
      (by rw [ht k hk, hi])) hle hli

include K in
/-- The end of chain `i` of the key in each lane. -/
theorem whole_chain.spec (p : Array Std.U64 3#usize) (P : Bytes) (hp : Holds p P) (e : S)
    (i : Std.Usize) (hi : i.val < 80) (start : Array S 3#usize) :
    lanes.whole_chain L p e i start ⦃ r => ∀ k < K.width, ∀ (x : Bytes) (e' : ℕ),
      e' < 2 ^ 32 → K.Holds start k x → K.lane e k = field e' →
      K.Holds r k (run (Spec.chain P e' i.val x 0 3)) ⦄ := by
  rw [lanes.whole_chain]
  refine WP.spec_bind (lanes_splat.spec K p P hp) fun p1 hp1 ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (swap.spec _) fun i2 hi2 ↦ ?_
  refine WP.spec_bind (K.splat i2) fun c hc ↦ ?_
  rw [cast_u32.spec i (by omega)] at hi2
  refine WP.spec_mono (whole_chain_loop.spec K 3 e p1 c start 0#u32 (by simp)) fun r hr ↦ ?_
  intro k hk x e' he hx hle
  exact hr k hk P x e' i.val he (by omega) (hp1 k hk) hx hle (by rw [hc k hk, hi2])

/-- The ends of the chains below `n` of key `e`. -/
def ends (P S : Bytes) (e n : ℕ) : List Bytes :=
  (List.range n).map fun i ↦
    run (Spec.chain P e i ((run (Spec.wotsSecrets P S e)).getD i []) 0 3)

theorem ends_succ (P S : Bytes) (e n : ℕ) : ends P S e (n + 1) =
    ends P S e n ++ [run (Spec.chain P e n ((run (Spec.wotsSecrets P S e)).getD n []) 0 3)] := by
  simp [ends, List.range_succ]

/-- There are 80 secrets. -/
theorem secrets_eq (P S : Bytes) (e : ℕ) : run (Spec.wotsSecrets P S e) =
    (List.range 80).map fun i ↦ (run (Spec.wotsSecrets P S e)).getD i [] := by
  have h : (run (Spec.wotsSecrets P S e)).length = 80 := by
    simp only [Spec.wotsSecrets, Spec.secrets, run_map]
    rw [show Spec.V * Spec.N = 80 * 20 from rfl]
    have hl := Wots.chunks_eq 80
      (run (Spec.shake256 (P ++ Spec.adrs Spec.WOTS_PRF e ++ S) (80 * 20))) (by rw [Hash.run_shake256]; simp)
    exact (congrArg List.length hl).trans (by simp)
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h1]

/-- The leaf is the hash of the 80 ends. -/
theorem node_zero (P S : Bytes) (e : ℕ) :
    node P S 0 e = run (Spec.th P (Spec.adrs Spec.WOTS_PK e) (ends P S e 80).flatten) := by
  simp only [node, Spec.wotsPk, run_bind, run_mapM]
  rw [secrets_eq, Wots.zipIdx_map_range, List.map_map]
  rfl

include K in
theorem leaves_loop'.spec (n : ℕ) (p : Array Std.U64 3#usize) (P seed : Bytes) (hp : Holds p P)
    (e : S) (starts : Array S 204#usize)
    (hs : ∀ i : Std.Usize, i.val < 80 → lanes.take L starts i ⦃ v => ∀ k < K.width, ∀ e' < 2 ^ 32,
      K.lane e k = field e' → K.Holds v k ((run (Spec.wotsSecrets P seed e')).getD i.val []) ⦄)
    (m : Array S 221#usize) (i : Std.Usize) (h : i.val + n = 80)
    (hm : ∀ k < K.width, ∀ e' < 2 ^ 32, K.lane e k = field e' →
      Filled K m k P e' (ends P seed e' i.val)) :
    lanes.leaves_loop L p e starts m i ⦃ r => ∀ k < K.width, ∀ e' < 2 ^ 32, K.lane e k = field e' →
      Filled K r k P e' (ends P seed e' 80) ⦄ := by
  induction n generalizing m i with
  | zero =>
    rw [lanes.leaves_loop, ite_eq_right (by rw [Wots.lt_V]; omega), WP.spec_ok]
    rwa [show i.val = 80 by omega] at hm
  | succ n ih =>
    have hi : i.val < 80 := by omega
    rw [lanes.leaves_loop, ite_eq_left (Wots.lt_V.2 hi)]
    refine WP.spec_bind (hs i hi) fun a ha ↦ ?_
    refine WP.spec_bind (whole_chain.spec K p P hp e i hi a) fun v hv ↦ ?_
    refine WP.spec_bind (UScalar.mul_spec (by simp only [hash.N]; scalar_tac)) fun i1 hi1 ↦ ?_
    have hi1 : i1.val = 20 * i.val := by simpa [hash.N] using hi1
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i2 hi2 ↦ ?_
    have hi2 : i2.val = 42 + 20 * i.val := by rw [hi2, hi1]; rfl
    refine WP.spec_bind (put.spec K m i.val hi i2 hi2 v) fun m1 hm1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i3 hi3 ↦ ?_
    have hi3 : i3.val = i.val + 1 := by simpa using hi3
    refine ih m1 i3 (by omega) fun k hk e' he hle ↦ ?_
    rw [hi3, ends_succ]
    exact hm1 k hk P e' _ _ (by simp [ends]) (hm k hk e' he hle)
      (hv k hk _ e' he (ha k hk e' he hle) hle)

include K in
/-- `seed_words` does not fail. -/
theorem seed_words_ok (seed : Array Std.U8 32#usize) : ∃ s, lanes.seed_words seed = ok s := by
  obtain ⟨p, -, hp⟩ := exists_ok (words_of.spec (Array.repeat 20#usize 0#u8))
  obtain ⟨r, hr, -⟩ := exists_ok (lanes_secrets.spec K p _ hp seed default)
  cases hs : lanes.seed_words seed <;> simp_all

include K in
/-- Lane `k` of the leaves from `first` on is leaf `first + k`. -/
theorem lanes_leaves.spec (p : Array Std.U64 3#usize) (P : Bytes) (hp : Holds p P)
    (seed : Array Std.U8 32#usize) (s : Array Std.U64 4#usize) (hs : lanes.seed_words seed = ok s)
    (first : Std.U32) (h : first.val + K.width ≤ 2 ^ 32) :
    lanes.leaves L p s first ⦃ r => ∀ k < K.width,
      K.Holds r k (node P (bytes seed.val) 0 (first.val + k)) ⦄ := by
  rw [lanes.leaves]
  refine WP.spec_bind (consecutive.spec K first h) fun e he ↦ ?_
  have h1 := lanes_secrets.spec K p P hp seed e
  rw [hs, bind_ok] at h1
  refine WP.spec_bind h1 fun starts hst ↦ ?_
  refine WP.spec_bind (lanes_splat.spec K p P hp) fun a ha ↦ ?_
  refine WP.spec_bind (leaf_message.spec K a e) fun m hm ↦ ?_
  refine WP.spec_bind (leaves_loop'.spec K 80 p P _ hp e starts hst m 0#usize (by simp)
    fun k hk e' he' hle ↦ hm k hk P e' he' (ha k hk) hle) fun m1 hm1 ↦ ?_
  refine WP.spec_mono (hash_leaf.spec K m1) fun r hr k hk ↦ ?_
  rw [node_zero]
  exact hr k hk P _ _ (by simp [ends]) (hm1 k hk _ (by omega) (he k hk))

end libxmss.Proofs
