import Libxmss.Proofs.Vrf.Shake

/-!
# The specification of leanVRF against the official one

The official specification is the Python of consensus-specs, `specs/izar/validator.md`, which has no pruned
trees. `pyNode`, and the right sides of `secret_official` and `proof_official`, are that Python written in
Lean by hand. Over all slots, the specification in Lean is equal to it. No test can show that: such a tree
has `2^33` nodes.
-/

open LeanVrf

namespace libxmss.Proofs.Vrf

/-- Python's `compute_vrf_node`. -/
def pyNode (seed : Bytes) : Nat → Nat → Bytes
  | 0, i => leaf (secret seed i) i
  | h+1, i => shake40 (pyNode seed h (2*i) ++ pyNode seed h (2*i+1))

/-- Over all slots, no node of the tree is a surrogate. -/
theorem covers_full (l i : Nat) (hl : l ≤ 32) (hi : i < 2^(32-l)) :
    coversRange 0 (2^32-1) l i = true := by
  unfold coversRange
  simp only [decide_eq_true_eq]
  have h : i * 2^l < 2^32 := by
    have := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos l)
    rwa [← Nat.pow_add, Nat.sub_add_cancel hl] at this
  refine ⟨by decide, ?_, Nat.zero_le _⟩
  omega

theorem node_full (seed : Bytes) : ∀ l i, l ≤ 32 → i < 2^(32-l) →
    treeNode seed 0 (2^32-1) l i = pyNode seed l i
  | 0, i, hl, hi => by rw [treeNode, covers_full 0 i hl hi, pyNode]; rfl
  | l+1, i, hl, hi => by
    have e : 2^(32-l) = 2 * 2^(32-(l+1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [treeNode, covers_full (l+1) i hl hi, pyNode, node_full seed l (2*i) (by omega) (by omega),
      node_full seed l (2*i+1) (by omega) (by omega)]
    rfl

/-- Python's `compute_vrf_root`. -/
theorem root_official (seed : Bytes) : publicKeyBytes seed 0 (2^32-1) = pyNode seed 32 0 :=
  node_full seed 32 0 (by decide) (by decide)

/-- Python's `compute_vrf_proof`, its values one after the other. -/
theorem proof_official (seed : Bytes) (slot : Nat) (h : slot < 2^32) :
    proveBytes seed 0 (2^32-1) slot =
      secret seed slot ++ ((List.range 32).map fun k => pyNode seed k ((slot / 2^k) ^^^ 1)).flatten := by
  unfold proveBytes siblingPath
  congr 2
  apply List.map_congr_left
  intro k hk
  have hk : k < 32 := List.mem_range.1 hk
  rw [Nat.shiftRight_eq_div_pow]
  apply node_full _ _ _ (by omega)
  apply Nat.xor_lt_two_pow
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]; exact h
  · exact Nat.one_lt_two_pow (by omega)

/-- A longer SHAKE256 output starts with a shorter one. -/
theorem shake256_take (d : Bytes) (n m : ℕ) (h : n ≤ m) :
    EthVRF.Shake.shake256 d n = (EthVRF.Shake.shake256 d m).take n := by
  rw [shake256_eq, shake256_eq, Hash.run_shake256, Hash.run_shake256, ← List.map_take,
    List.take_range, Nat.min_eq_left h]

/-- Python's `compute_vrf_secret`, which reads `offset + 40` bytes and drops `offset`. -/
theorem secret_official (seed : Bytes) (i : Nat) :
    secret seed i = (EthVRF.Shake.shake256 (secretDomain ++ seed ++ littleEndian 8 (i / 1024))
      (40 * (i % 1024) + 40)).drop (40 * (i % 1024)) := by
  have hi := Nat.mod_lt i (show 0 < 1024 by decide)
  rw [shake256_take _ (40 * (i % 1024) + 40) 40960 (by omega), List.drop_take]
  unfold secret secretBatch
  simp only [batchSize, valueBytes]
  rw [show i % 1024 * 40 = 40 * (i % 1024) by omega, show 40*(i%1024)+40 - 40*(i%1024) = 40 by omega]

end libxmss.Proofs.Vrf
