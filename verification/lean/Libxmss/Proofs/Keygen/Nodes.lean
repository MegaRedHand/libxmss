import Libxmss.Proofs.Tree

/-! # The nodes of the specification's tree

`node` gives each node of the tree on its own, so that the Rust code, which builds the tree one
subtree at a time, and the specification, which builds it one level at a time, can be compared. -/

open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.Keygen

/-- Node `j` of level `z` of the tree over the one-time keys of `S`. -/
def node (P S : Bytes) : ℕ → ℕ → Bytes
  | 0, j => run (Spec.wotsPk P S j)
  | z + 1, j => run (Spec.treeNode P (z + 1) j (node P S z (2 * j) ++ node P S z (2 * j + 1)))

/-- The `n` nodes of level `z` from node `first` on. -/
def nodes (P S : Bytes) (z first n : ℕ) : List Bytes :=
  (List.range n).map fun j ↦ node P S z (first + j)

@[simp] theorem nodes_length (P S : Bytes) (z first n : ℕ) : (nodes P S z first n).length = n := by
  simp [nodes]

theorem nodes_getD (P S : Bytes) (z first n j : ℕ) (h : j < n) :
    (nodes P S z first n).getD j [] = node P S z (first + j) := by
  simp [nodes, List.getD_eq_getElem?_getD, h]

theorem getD_map_range (f : ℕ → List Bytes) (n i : ℕ) (h : i < n) :
    ((List.range n).map f).getD i [] = f i := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The nodes above a level are hashed from its pairs. -/
theorem nodes_above (P S : Bytes) (z first n m : ℕ) (h : m / 2 = n) :
    (List.range n).map (fun j ↦ run (Spec.treeNode P (z + 1) (first + j)
      ((nodes P S z (2 * first) m).getD (2 * j) [] ++
        (nodes P S z (2 * first) m).getD (2 * j + 1) []))) = nodes P S (z + 1) first n := by
  refine List.map_congr_left fun j hj ↦ ?_
  have hj := List.mem_range.1 hj
  rw [nodes_getD _ _ _ _ _ _ (by omega), nodes_getD _ _ _ _ _ _ (by omega), node]
  simp only [Nat.mul_add, Nat.add_assoc]

/-- The specification's levels above the first `n` leaves. -/
theorem run_merkle (P S : Bytes) (n h : ℕ) :
    run (Spec.merkle (Spec.treeNode P) 0 h (nodes P S 0 0 n)) =
      (List.range (h + 1)).map fun z ↦ nodes P S z 0 (n / 2 ^ z) := by
  induction h with
  | zero => simp [Spec.merkle]
  | succ h ih =>
    rw [Spec.merkle, run_bind, ih]
    simp only [run_bind, run_mapM, run_pure]
    rw [List.range_succ (n := h + 1), List.map_append, List.map_singleton]
    congr 2
    rw [List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat, nodes_length]
    have := nodes_above P S h 0 (n / 2 ^ (h + 1)) (n / 2 ^ h) (by
      rw [Nat.div_div_eq_div_mul, ← pow_succ])
    rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.zero_div]
    exact this

/-- The spine from level `z` up has a level for each `z` to the root. -/
theorem spine_length (P S : Bytes) (k z : ℕ) (top : Bytes) :
    (run (Spec.spine P S z top k)).length = k + 1 := by
  induction k generalizing z top with
  | zero => simp [Spec.spine]
  | succ k ih => simp [Spec.spine, ih]

/-- The levels of the spine have two nodes, and the root's has one. -/
theorem spine_width (P S : Bytes) (k z i : ℕ) (top : Bytes) (hi : i ≤ k) :
    ((run (Spec.spine P S z top k)).getD i []).length = if i < k then 2 else 1 := by
  induction k generalizing z top i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [Spec.spine]
  | succ k ih =>
    simp only [Spec.spine, run_bind, run_pure]
    cases i with
    | zero => simp
    | succ i =>
      rw [List.getD_cons_succ, ih _ _ _ (by omega)]
      simp

/-- The levels from `c` up of a tree pruned to the leaf indices below `2^b`. -/
def upper (P S : Bytes) (b c : ℕ) : List (List Bytes) :=
  (List.range (b - c)).map (fun i ↦ nodes P S (c + i) 0 (2 ^ (b - c - i))) ++
    run (Spec.spine P S b (node P S b 0) (32 - b))

theorem upper_length (P S : Bytes) (b c : ℕ) (hc : c ≤ b) (hb : b ≤ 32) :
    (upper P S b c).length = 33 - c := by
  simp only [upper, List.length_append, List.length_map, List.length_range, spine_length]
  omega

/-- The number of nodes of each level. -/
theorem upper_width (P S : Bytes) (b c i : ℕ) (hc : c ≤ b) (hb : b ≤ 32) (hi : i < 33 - c) :
    ((upper P S b c).getD i []).length =
      if c + i < b then 2 ^ (b - (c + i)) else if c + i < 32 then 2 else 1 := by
  by_cases h : c + i < b
  · rw [ite_eq_left h, upper, List.getD_append _ _ _ _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, show i < b - c by omega, Nat.sub_sub]
  · rw [ite_eq_right h, upper, List.getD_append_right _ _ _ _ (by simp; omega),
      spine_width _ _ _ _ _ _ (by simp; omega)]
    simp only [List.length_map, List.length_range]
    congr 1
    exact propext (by omega)

/-- The levels from `c` up are the levels from 0 up without the first `c`. -/
theorem upper_drop (P S : Bytes) (b c : ℕ) (hc : c ≤ b) :
    (upper P S b 0).drop c = upper P S b c := by
  rw [upper, upper, List.drop_append_of_le_length (by simpa using hc)]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [Nat.sub_sub]

/-- The specification's key generation, with its tree given by `upper`. -/
theorem run_keygen (S : Bytes) (b : Fin (Spec.H + 1)) :
    run (Spec.keygen S b) =
      let o := run (Spec.shake256 (Spec.TAG ++ List.replicate 4 0 ++ Spec.be 4 0 ++
        Spec.be 4 (2 ^ b.val - 1) ++ Spec.adrs Spec.KEYS ++ S) 52)
      let P := o.take 20
      let root := ((upper P S b.val 0).getD 32 []).getD 0 []
      (P ++ root, ⟨S, P, o.drop 20, root, b.val, upper P S b.val (min 10 b.val)⟩) := by
  have hb : b.val ≤ 32 := Nat.le_of_lt_succ b.isLt
  simp only [Spec.keygen, run_bind, run_mapM, run_pure, show Spec.N = 20 from rfl,
    show Spec.H = 32 from rfl, show Spec.CACHED = 10 from rfl, show 20 + 32 = 52 from rfl]
  generalize run (Spec.shake256 _ 52) = o
  have hl : ∀ P : Bytes, (List.range (2 ^ b.val)).map (fun e ↦ run (Spec.wotsPk P S e)) =
      nodes P S 0 0 (2 ^ b.val) := by
    intro P
    simp only [nodes, node, Nat.zero_add]
  have ht : ∀ P : Bytes, (((List.range (b.val + 1)).map fun z ↦
      nodes P S z 0 (2 ^ b.val / 2 ^ z)).getD b.val []).getD 0 [] = node P S b.val 0 := by
    intro P
    rw [getD_map_range _ _ _ (by omega), Nat.div_self (Nat.two_pow_pos _),
      nodes_getD _ _ _ _ _ _ Nat.one_pos]
  have hu : ∀ P : Bytes, ((List.range (b.val + 1)).map fun z ↦
      nodes P S z 0 (2 ^ b.val / 2 ^ z)).dropLast ++
        run (Spec.spine P S b.val (node P S b.val 0) (32 - b.val)) = upper P S b.val 0 := by
    intro P
    rw [List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat, upper]
    congr 1
    refine List.map_congr_left fun z hz ↦ ?_
    have hz := List.mem_range.1 hz
    rw [Nat.pow_div hz.le (by decide), Nat.zero_add, Nat.sub_zero]
  simp only [hl, run_merkle, ht, hu]
  rw [upper_drop _ _ _ _ (Nat.min_le_right _ _)]

end libxmss.Proofs.Keygen
