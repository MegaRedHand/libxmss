import Libxmss.Proofs.Lanes.Hash.Words
import Libxmss.Proofs.Lanes.Arrays
import Libxmss.Proofs.Tree
import Libxmss.Proofs.Vrf.Official

/-! # leanVRF: which nodes of the tree are above slots of the range -/

open Aeneas Aeneas.Std Result
open leanXMSS libxmss.Proofs.Hash
open leanXMSS.Spec (Bytes)
open LeanVrf hiding Bytes

namespace libxmss.Proofs.Vrf

/-- Node `i` of height `z` of the tree. -/
def nodeOf (t : vrf.Tree) (z i : ℕ) : Bytes :=
  treeNode (bytes t.seed.val) t.first.val t.last.val z i

/-- Whether that node is above a slot of the range. -/
def Covers (t : vrf.Tree) (z i : ℕ) : Prop :=
  t.first.val / 2 ^ z ≤ i ∧ i ≤ t.last.val / 2 ^ z

instance (t : vrf.Tree) (z i : ℕ) : Decidable (Covers t z i) := by unfold Covers; infer_instance

theorem covers_iff {t : vrf.Tree} (ht : t.first.val ≤ t.last.val) (z i : ℕ) :
    coversRange t.first.val t.last.val z i = true ↔ Covers t z i := by
  have hp := Nat.two_pow_pos z
  unfold coversRange Covers
  simp only [decide_eq_true_eq, ht, true_and]
  rw [Nat.le_div_iff_mul_le hp, ← Nat.lt_succ_iff (n := i), Nat.div_lt_iff_lt_mul hp, Nat.succ_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

/-- A node above no slot of the range is a surrogate. -/
theorem node_outside {t : vrf.Tree} (ht : t.first.val ≤ t.last.val) {z i : ℕ} (h : ¬ Covers t z i) :
    nodeOf t z i = surrogate (bytes t.seed.val) i z := by
  have h : coversRange t.first.val t.last.val z i = false := by
    rw [← covers_iff ht] at h; simpa using h
  cases z <;> rw [nodeOf, treeNode, h] <;> rfl

theorem node_leaf {t : vrf.Tree} (ht : t.first.val ≤ t.last.val) {i : ℕ} (h : Covers t 0 i) :
    nodeOf t 0 i = pyNode (bytes t.seed.val) 0 i := by
  rw [nodeOf, treeNode, (covers_iff ht 0 i).2 h]; rfl

theorem node_succ {t : vrf.Tree} (ht : t.first.val ≤ t.last.val) {z i : ℕ} (h : Covers t (z + 1) i) :
    nodeOf t (z + 1) i = node (nodeOf t z (2 * i)) (nodeOf t z (2 * i + 1)) := by
  rw [nodeOf, treeNode, (covers_iff ht (z + 1) i).2 h]; rfl

/-- A node above slots of the range only is that of the tree over all slots. -/
theorem node_inside {t : vrf.Tree} (ht : t.first.val ≤ t.last.val) (z : ℕ) : ∀ i,
    t.first.val ≤ i * 2 ^ z → (i + 1) * 2 ^ z ≤ t.last.val + 1 →
      nodeOf t z i = pyNode (bytes t.seed.val) z i := by
  have cov (z i : ℕ) (h1 : t.first.val ≤ i * 2 ^ z) (h2 : (i + 1) * 2 ^ z ≤ t.last.val + 1) :
      Covers t z i := by
    have hp := Nat.two_pow_pos z
    refine ⟨Nat.div_le_of_le_mul (by rwa [Nat.mul_comm]), (Nat.le_div_iff_mul_le hp).2 ?_⟩
    rw [Nat.succ_mul] at h2
    omega
  induction z with
  | zero => exact fun i h1 h2 ↦ node_leaf ht (cov 0 i h1 h2)
  | succ z ih =>
    intro i h1 h2
    rw [node_succ ht (cov _ i h1 h2)]
    rw [pow_succ] at h1 h2
    have hp := Nat.two_pow_pos z
    rw [ih (2 * i) (by linarith) (by linarith), ih (2 * i + 1) (by linarith) (by linarith)]
    rfl

/-- The parent of a node above a slot of the range is above it too. -/
theorem covers_parent {t : vrf.Tree} {z i : ℕ} (h : Covers t z i) : Covers t (z + 1) (i / 2) := by
  unfold Covers at *
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  omega

/-- A child of a node above no slot of the range is above none either. -/
theorem covers_of_mem {t : vrf.Tree} {z i : ℕ} (h1 : t.first.val ≤ i) (h2 : i ≤ t.last.val) :
    Covers t z (i / 2 ^ z) :=
  ⟨Nat.div_le_div_right h1, Nat.div_le_div_right h2⟩

/-! ## The functions that say it, and the surrogate -/

theorem shr64.spec (x : Std.U64) (z : Std.U32) (h : z.val < 64) :
    (x >>> z) ⦃ r => r.val = x.val / 2 ^ z.val ⦄ := by
  refine WP.spec_mono (U64.ShiftRight_spec x z (by simpa using h)) fun r hr ↦ ?_
  rw [hr.1, Nat.shiftRight_eq_div_pow]

theorem shr32.spec (x : Std.U32) (z : Std.U32) (h : z.val < 32) :
    (x >>> z) ⦃ r => r.val = x.val / 2 ^ z.val ⦄ := by
  refine WP.spec_mono (U32.ShiftRight_spec x z (by simpa using h)) fun r hr ↦ ?_
  rw [hr.1, Nat.shiftRight_eq_div_pow]

theorem shl64.spec (x : Std.U64) (z : Std.U32) (hz : z.val < 64) (h : x.val * 2 ^ z.val < 2 ^ 64) :
    (x <<< z) ⦃ r => r.val = x.val * 2 ^ z.val ⦄ := by
  refine WP.spec_mono (U64.ShiftLeft_spec x z (by simpa using hz)) fun r hr ↦ ?_
  rw [hr.1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  simpa [U64.size, U64.numBits] using h

theorem cast64 (x : Std.U32) : (UScalar.cast .U64 x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq .U64 x (by scalar_tac)

theorem usize64 (x : Std.Usize) : (UScalar.cast .U64 x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq .U64 x (by
    have hb : UScalarTy.Usize.numBits ≤ 64 := by have := System.Platform.numBits_eq; simp
    exact x.hBounds.trans_le (Nat.pow_le_pow_right (by decide) hb))

theorem to_usize {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 32) :
    (UScalar.cast .Usize x).val = x.val := by
  have hb : 32 ≤ UScalarTy.Usize.numBits := by have := System.Platform.numBits_eq; simp
  exact UScalar.cast_val_mod_pow_of_inBounds_eq .Usize x
    (h.trans_le (Nat.pow_le_pow_right (by decide) hb))

/-- Lengths below `2^32` are far from the end of a `usize`. -/
theorem usize_max : 2 ^ 32 - 1 ≤ Std.Usize.max := by scalar_tac

theorem outside.spec (t : vrf.Tree) (z : Std.U32) (i : Std.U64) (hz : z.val < 64) :
    t.outside z i ⦃ r => r = !decide (Covers t z.val i.val) ⦄ := by
  rw [vrf.Tree.outside]
  simp only [lift, bind_ok]
  refine WP.spec_bind (shr64.spec _ z hz) fun a ha ↦ ?_
  rw [cast64] at ha
  by_cases h : i > a
  · have : ¬ Covers t z.val i.val := fun hc ↦ by have := hc.2; scalar_tac
    simp [h, this]
  · rw [ite_eq_right h]
    refine WP.spec_bind (shr64.spec _ z hz) fun b hb ↦ ?_
    rw [cast64] at hb
    rw [WP.spec_ok]
    by_cases h' : i < b
    · have : ¬ Covers t z.val i.val := fun hc ↦ by have := hc.1; scalar_tac
      simp [h', this]
    · have : Covers t z.val i.val := ⟨by scalar_tac, by scalar_tac⟩
      simp [h', this]

theorem inside.spec (t : vrf.Tree) (z : Std.U32) (i : Std.U64) (hz : z.val < 64)
    (h : (i.val + 1) * 2 ^ z.val < 2 ^ 64) :
    t.inside z i ⦃ r => r = true ↔
      t.first.val ≤ i.val * 2 ^ z.val ∧ (i.val + 1) * 2 ^ z.val ≤ t.last.val + 1 ⦄ := by
  have hp := Nat.two_pow_pos z.val
  have h' : i.val * 2 ^ z.val + 2 ^ z.val < 2 ^ 64 := by rwa [Nat.succ_mul] at h
  have h1 : i.val + 1 < 2 ^ 64 := (Nat.le_mul_of_pos_right _ hp).trans_lt h
  rw [vrf.Tree.inside]
  refine WP.spec_bind (shl64.spec i z hz (by omega)) fun a ha ↦ ?_
  simp only [lift, bind_ok]
  have hf := cast64 t.first
  have hl := cast64 t.last
  by_cases hge : a >= UScalar.cast .U64 t.first
  · rw [ite_eq_left hge]
    refine WP.spec_bind (U64.add_spec (by scalar_tac)) fun b hb ↦ ?_
    have hb : b.val = i.val + 1 := by simpa using hb
    refine WP.spec_bind (shl64.spec b z hz (by rwa [hb])) fun c hc ↦ ?_
    rw [hb] at hc
    have : 0 < c.val := by rw [hc]; positivity
    refine WP.spec_bind (U64.sub_spec (by scalar_tac)) fun d hd ↦ ?_
    rw [WP.spec_ok]
    have : t.first.val ≤ i.val * 2 ^ z.val := by scalar_tac
    simp only [this, true_and, ← hc, decide_eq_true_eq]
    constructor <;> intro _ <;> scalar_tac
  · rw [ite_eq_right hge, WP.spec_ok]
    have : ¬ t.first.val ≤ i.val * 2 ^ z.val := by scalar_tac
    simp [this]

/-- Eight bytes of a number, as the specification writes them. -/
theorem le8 (x : Std.U64) :
    bytes (core.num.U64.to_le_bytes x).val = littleEndian 8 x.val := by
  rw [u64_to_le_bytes, Keccak.wordBytes, littleEndian]
  refine List.map_congr_left fun k hk ↦ ?_
  have hk : k < 8 := by simpa using hk
  refine UInt8.toNat_inj.1 ?_
  have : (8 * k) % 18446744073709551616 % 64 = 8 * k := by omega
  simp [word, this]

theorem surrogate.spec (t : vrf.Tree) (z : Std.U32) (i : Std.U64) (hz : z.val < 256) :
    t.surrogate z i ⦃ r => bytes r.val = surrogate (bytes t.seed.val) i.val z.val ⦄ := by
  rw [vrf.Tree.surrogate]
  refine WP.spec_bind Sponge.new.spec fun s0 h0 ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h0) fun s1 h1 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h1) fun s2 h2 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h2) fun s3 h3 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h3) fun s4 h4 ↦ ?_
  refine WP.spec_mono (Sponge.shake256.spec 40#usize s4 _ h4) fun r hr ↦ ?_
  rw [hr, surrogate, shake40, shake256_eq]
  have hc : (UScalar.cast .U8 z).val = z.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq .U8 z (by simpa using hz)
  have e : littleEndian 1 z.val = bytes [UScalar.cast .U8 z] := by
    simp only [littleEndian, List.range_one, List.map_singleton, bytes, List.cons.injEq, and_true]
    refine UInt8.toNat_inj.1 ?_
    change z.val >>> 0 % 256 % 256 = (UScalar.cast .U8 z).val
    rw [hc]
    simp [Nat.mod_eq_of_lt hz]
  rw [e, ← le8]
  simp only [to_slice_val, List.nil_append, Array.make_val, UScalar.ofNatCore_val_eq]
  rfl

end libxmss.Proofs.Vrf
