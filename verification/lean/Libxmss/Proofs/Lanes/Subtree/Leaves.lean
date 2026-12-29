import Libxmss.Proofs.Keygen.Nodes
import Libxmss.Proofs.Lanes.Arrays

/-! # The leaves in the lanes are the specification's -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

open Keygen (node)

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

include K in
theorem two_chains_loop.spec (n : ℕ) (e : S) (p : Array S 3#usize) (chain_a chain_b : S)
    (a b : Array S 3#usize) (j : Std.U32) (h : j.val + n = 3) :
    lanes.two_chains_loop L e p chain_a chain_b a b j ⦃ r => ∀ k < K.width,
      ∀ (P : Bytes) (e' : ℕ), e' < 2 ^ 32 → K.Holds p k P → K.lane e k = field e' →
        (∀ (x : Bytes) (i' : ℕ), i' < 2 ^ 32 → K.Holds a k x → K.lane chain_a k = field i' →
          K.Holds r.1 k (run (Spec.chain P e' i' x j.val 3))) ∧
        ∀ (x : Bytes) (i' : ℕ), i' < 2 ^ 32 → K.Holds b k x → K.lane chain_b k = field i' →
          K.Holds r.2 k (run (Spec.chain P e' i' x j.val 3)) ⦄ := by
  induction n generalizing a b j with
  | zero =>
    rw [lanes.two_chains_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    intro k hk P e' he hp hle
    constructor <;> intro x i' hi hv hli <;> rwa [Wots.run_chain_done _ _ _ _ _ _ (by omega)]
  | succ n ih =>
    rw [lanes.two_chains_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (swap.spec j) fun i hi ↦ ?_
    refine WP.spec_bind (K.splat i) fun t ht ↦ ?_
    refine WP.spec_bind (chain_hash.spec K p a e chain_a t) fun sa hsa ↦ ?_
    refine WP.spec_bind (WP.spec_mono (hash_of_many.spec K sa) hsa) fun a1 ha1 ↦ ?_
    refine WP.spec_bind (chain_hash.spec K p b e chain_b t) fun sb hsb ↦ ?_
    refine WP.spec_bind (WP.spec_mono (hash_of_many.spec K sb) hsb) fun b1 hb1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun j1 hj1 ↦ ?_
    have hj1 : j1.val = j.val + 1 := by simpa using hj1
    refine WP.spec_mono (ih a1 b1 j1 (by omega)) fun r hr k hk P e' he hp hle ↦ ?_
    obtain ⟨r1, r2⟩ := hr k hk P e' he hp hle
    have hlt : j.val < 3 := by omega
    constructor <;> intro x i' hi' hv hli <;>
      rw [Wots.run_chain_step _ _ _ _ _ _ hlt, ← hj1]
    · exact r1 _ i' hi' (ha1 k hk P x e' i' j.val he hi' (by omega) hp hv hle hli
        (by rw [ht k hk, hi])) hli
    · exact r2 _ i' hi' (hb1 k hk P x e' i' j.val he hi' (by omega) hp hv hle hli
        (by rw [ht k hk, hi])) hli

include K in
/-- The ends of chains `i` and `i + 1` of the key in each lane. -/
theorem two_chains.spec (p : Array Std.U64 3#usize) (P : Bytes) (hp : Holds p P) (e : S)
    (i : Std.Usize) (hi : i.val + 1 < 80) (a b : Array S 3#usize) :
    lanes.two_chains L p e i a b ⦃ r => ∀ k < K.width, ∀ e' < 2 ^ 32, K.lane e k = field e' →
      (∀ x, K.Holds a k x → K.Holds r.1 k (run (Spec.chain P e' i.val x 0 3))) ∧
      ∀ x, K.Holds b k x → K.Holds r.2 k (run (Spec.chain P e' (i.val + 1) x 0 3)) ⦄ := by
  have hc := cast_u32.spec i (by omega)
  rw [lanes.two_chains]
  refine WP.spec_bind (lanes_splat.spec K p P hp) fun p1 hp1 ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (swap.spec _) fun i2 hi2 ↦ ?_
  refine WP.spec_bind (K.splat i2) fun ca hca ↦ ?_
  refine WP.spec_bind (UScalar.add_spec (by rw [hc]; scalar_tac)) fun i4 hi4 ↦ ?_
  have hi4 : i4.val = i.val + 1 := by rw [hc] at hi4; simpa using hi4
  refine WP.spec_bind (swap.spec i4) fun i5 hi5 ↦ ?_
  refine WP.spec_bind (K.splat i5) fun cb hcb ↦ ?_
  rw [hc] at hi2
  rw [hi4] at hi5
  refine WP.spec_mono (two_chains_loop.spec K 3 e p1 ca cb a b 0#u32 (by simp))
    fun r hr k hk e' he hle ↦ ?_
  obtain ⟨r1, r2⟩ := hr k hk P e' he (hp1 k hk) hle
  exact ⟨fun x hx ↦ r1 x i.val (by omega) hx (by rw [hca k hk, hi2]),
    fun x hx ↦ r2 x (i.val + 1) (by omega) hx (by rw [hcb k hk, hi5])⟩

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
    (m : Array S 221#usize) (i : Std.Usize) (h : i.val + 2 * n = 80)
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
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
    have hi1 : i1.val = i.val + 1 := by simpa using hi1
    refine WP.spec_bind (hs i1 (by omega)) fun b hb ↦ ?_
    refine WP.spec_bind (two_chains.spec K p P hp e i (by omega) a b) ?_
    rintro ⟨v, w⟩ hvw
    refine WP.spec_bind (UScalar.mul_spec (by simp only [hash.N]; scalar_tac)) fun i2 hi2 ↦ ?_
    have hi2 : i2.val = 20 * i.val := by simpa [hash.N] using hi2
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i3 hi3 ↦ ?_
    have hi3 : i3.val = 42 + 20 * i.val := by rw [hi3, hi2]; rfl
    refine WP.spec_bind (put.spec K m i.val hi i3 hi3 v) fun m1 hm1 ↦ ?_
    refine WP.spec_bind (UScalar.mul_spec (by simp only [hash.N]; scalar_tac)) fun i4 hi4 ↦ ?_
    have hi4 : i4.val = 20 * (i.val + 1) := by rw [← hi1]; simpa [hash.N] using hi4
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i5 hi5 ↦ ?_
    have hi5 : i5.val = 42 + 20 * (i.val + 1) := by rw [hi5, hi4]; rfl
    refine WP.spec_bind (put.spec K m1 (i.val + 1) (by omega) i5 hi5 w) fun m2 hm2 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i6 hi6 ↦ ?_
    have hi6 : i6.val = i.val + 1 + 1 := by simpa using hi6
    refine ih m2 i6 (by omega) fun k hk e' he hle ↦ ?_
    obtain ⟨h1, h2⟩ := hvw k hk e' he hle
    have hb := hb k hk e' he hle
    rw [hi1] at hb
    rw [hi6, ends_succ, ends_succ]
    exact hm2 k hk P e' _ _ (by simp [ends]) (hm1 k hk P e' _ _ (by simp [ends])
      (hm k hk e' he hle) (h1 _ (ha k hk e' he hle))) (h2 _ hb)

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
  refine WP.spec_bind (leaves_loop'.spec K 40 p P _ hp e starts hst m 0#usize (by simp)
    fun k hk e' he' hle ↦ hm k hk P e' he' (ha k hk) hle) fun m1 hm1 ↦ ?_
  refine WP.spec_mono (hash_leaf.spec K m1) fun r hr k hk ↦ ?_
  rw [node_zero]
  exact hr k hk P _ _ (by simp [ends]) (hm1 k hk _ (by omega) (he k hk))

end libxmss.Proofs
