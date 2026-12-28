import Libxmss.Proofs.Signer.Signature
import Libxmss.Proofs.Vrf.Keygen

/-! # leanVRF: a key and its proofs -/

open Aeneas Aeneas.Std Result
open leanXMSS libxmss.Proofs.Hash
open leanXMSS.Spec (Bytes)
open LeanVrf hiding Bytes

namespace libxmss.Proofs.Vrf

/-- What a key holds: from the height that it keeps up to the root the nodes `F` above slots of the range,
with the siblings of their ends, and below that height nothing, or the nodes below one node. -/
structure KeyIs (k : vrf.Key) (F : ℕ → ℕ → Bytes) : Prop where
  range : k.tree.first.val ≤ k.tree.last.val
  height : k.tree.kept = ok k.height
  grows : Grows k.tree F k.height.val
  length : k.upper.val.length = 33 - k.height.val
  upper : ∀ z, k.height.val ≤ z → z < 32 → RunIs F z (2 * (k.tree.first.val / 2 ^ (z + 1)))
    (2 * count k.tree (z + 1)) k.upper.val[z - k.height.val]!
  top : RunIs F 32 0 1 k.upper.val[32 - k.height.val]!
  near : k.near.val.length = 0 ∨
    LevelsAre (nodeOf k.tree) 10 k.height.val k.near_at.val 1 k.near

theorem KeyIs.kept {k : vrf.Key} {F : ℕ → ℕ → Bytes} (h : KeyIs k F) :
    k.height.val ≤ 16 ∧ count k.tree k.height.val ≤ 2 ^ 16 + 1 := by
  have := kept.spec k.tree h.range
  rwa [h.height, WP.spec_ok] at this

theorem HEIGHT_val : vrf.HEIGHT.val = 32 := by rw [vrf.HEIGHT]; rfl

/-! ## From the nodes of one height to the root -/

theorem and_one.spec (x : Std.U64) : (x &&& 1#u64).val = x.val % 2 := by
  rw [UScalar.val_and]; exact Nat.and_one_is_mod _

theorem and_one_usize.spec (x : Std.Usize) : (x &&& 1#usize).val = x.val % 2 := by
  rw [UScalar.val_and]; exact Nat.and_one_is_mod _

/-- `pad` adds the siblings of the ends. -/
theorem pad.spec (t : vrf.Tree) (ht : t.first.val ≤ t.last.val) {F : ℕ → ℕ → Bytes} {low : ℕ}
    (hF : Grows t F low) (z : Std.U32) (hlow : low ≤ z.val) (hz : z.val < 32) (r : vrf.Run)
    (hc : count t z.val ≤ 2 ^ 16 + 1) (h : RunIs F z.val (t.first.val / 2 ^ z.val) (count t z.val) r) :
    t.pad z r ⦃ x => RunIs F z.val (2 * (t.first.val / 2 ^ (z.val + 1))) (2 * count t (z.val + 1)) x ⦄ := by
  have hle := Nat.div_le_div_right (c := 2 ^ z.val) ht
  have e1 : t.first.val / 2 ^ (z.val + 1) = t.first.val / 2 ^ z.val / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have e2 : t.last.val / 2 ^ (z.val + 1) = t.last.val / 2 ^ z.val / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have hs := h.start_eq
  have hl := h.length
  have hlast : t.last.val / 2 ^ z.val ≤ t.last.val := Nat.div_le_self _ _
  unfold count at *
  rw [e1, e2]
  set s := t.first.val / 2 ^ z.val with hsdef
  set e := t.last.val / 2 ^ z.val with hedef
  have out (i : ℕ) (hi : i < s ∨ e < i) : F z.val i = surrogate (bytes t.seed.val) i z.val :=
    hF.outside _ hlow i fun hc ↦ by have := hc.1; have := hc.2; omega
  rw [vrf.Tree.pad]
  simp only [lift, bind_ok]
  have ha := and_one.spec r.start
  have h1 : (1#u64 : Std.U64).val = 1 := rfl
  -- The nodes with the left sibling: from `2 * (s / 2)` to `e`.
  refine WP.spec_bind (Pₘ := fun x : Values × Std.U64 ↦ x.2.val = 2 * (s / 2) ∧
    x.2.val + x.1.val.length = s ∧ ∀ j < x.1.val.length, bytes x.1.val[j]!.val = F z.val (x.2.val + j))
    ?_ ?_
  · by_cases hodd : r.start &&& 1#u64 = 1#u64
    · rw [ite_eq_left hodd]
      rw [hodd, h1] at ha
      refine WP.spec_bind (U64.sub_spec (by omega)) fun a ha' ↦ ?_
      refine WP.spec_bind (surrogate.spec t z a (by omega)) fun x hx ↦ ?_
      refine WP.spec_bind (alloc.vec.Vec.push_spec _ x (by simp; have := usize_max; omega))
        fun v hv ↦ ?_
      rw [WP.spec_ok]
      have hv : v.val = [x] := by simpa using hv
      simp only [hv, List.length_singleton]
      refine ⟨by omega, by omega, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := by omega
      rw [Nat.add_zero, out _ (.inl (by omega)), ← hx]
      rfl
    · rw [ite_eq_right hodd, WP.spec_ok]
      have : r.start.val % 2 ≠ 1 := fun h ↦ hodd (UScalar.eq_of_val_eq (by rw [ha, h, h1]))
      exact ⟨by simp only; omega, by simp; omega, fun j hj ↦ by simp at hj⟩
  rintro ⟨v, a⟩ ⟨h2, h3, h4⟩
  simp only at h2 h3 h4
  refine WP.spec_bind (vrf_append.spec v _ (by rw [deref_val]; omega)) fun w hw ↦ ?_
  rw [deref_val] at hw
  have hwl : w.val.length = v.val.length + r.nodes.val.length := by rw [hw, List.length_append]
  have hwv : ∀ j < w.val.length, bytes w.val[j]!.val = F z.val (a.val + j) := by
    intro j hj
    rw [hw]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
    by_cases hjv : j < v.val.length
    · rw [ite_eq_left hjv, ← List.getElem!_eq_getElem?_getD]; exact h4 j hjv
    · rw [ite_eq_right hjv, ← List.getElem!_eq_getElem?_getD, h.value _ (by omega)]
      congr 1; omega
  have hb := and_one_usize.spec (alloc.vec.Vec.len w)
  rw [alloc.vec.Vec.len_val] at hb
  have hb : (alloc.vec.Vec.len w &&& 1#usize).val = w.val.length % 2 := hb
  have h1' : (1#usize : Std.Usize).val = 1 := rfl
  change (if alloc.vec.Vec.len w &&& 1#usize = 1#usize then _ else _) ⦃ _ ⦄
  by_cases hodd : alloc.vec.Vec.len w &&& 1#usize = 1#usize
  · rw [ite_eq_left hodd]
    rw [hodd, h1'] at hb
    have hc64 : (UScalar.cast .U64 (alloc.vec.Vec.len w)).val = w.val.length := by
      rw [usize64]; exact alloc.vec.Vec.len_val w
    refine WP.spec_bind (U64.add_spec (by scalar_tac)) fun b hb' ↦ ?_
    refine WP.spec_bind (surrogate.spec t z b (by omega)) fun x hx ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec w x (by have := usize_max; omega)) fun y hy ↦ ?_
    rw [WP.spec_ok]
    refine ⟨h2, by simp only [hy, List.length_append, List.length_singleton]; omega, fun j hj ↦ ?_⟩
    simp only [hy]
    rw [getElem!_push, ← h2]
    by_cases hj' : j = w.val.length
    · rw [ite_eq_left hj', hx, out _ (.inr (by omega))]
      congr 1; omega
    · rw [ite_eq_right hj', hwv j (by omega)]
  · rw [ite_eq_right hodd, WP.spec_ok]
    have : w.val.length % 2 ≠ 1 := fun h ↦ hodd (UScalar.eq_of_val_eq (by rw [hb, h, h1']))
    refine ⟨h2, by simp only; omega, fun j hj ↦ ?_⟩
    rw [← h2]
    exact hwv j (by omega)

theorem count_succ (t : vrf.Tree) (z : ℕ) (h : count t z ≤ 2 ^ 16 + 1) :
    count t (z + 1) ≤ 2 ^ 16 + 1 := by
  unfold count at *
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  omega

theorem from_nodes_loop.spec (t : vrf.Tree) (ht : t.first.val ≤ t.last.val) {F : ℕ → ℕ → Bytes}
    (e : dispatch.Engine) (h : ℕ) (hF : Grows t F h) (h32 : h ≤ 32) (n : ℕ) :
    ∀ (r : vrf.Run) (u : alloc.vec.Vec vrf.Run) (z : Std.U32), z.val + n = 32 → h ≤ z.val →
      count t z.val ≤ 2 ^ 16 + 1 → RunIs F z.val (t.first.val / 2 ^ z.val) (count t z.val) r →
      u.val.length = z.val - h →
      (∀ y, h ≤ y → y < z.val → RunIs F y (2 * (t.first.val / 2 ^ (y + 1)))
        (2 * count t (y + 1)) u.val[y - h]!) →
      vrf.Key.from_nodes_loop t.seed t.first t.last e r u z ⦃ x =>
        RunIs F 32 0 1 x.1 ∧ x.2.val.length = 32 - h ∧
          ∀ y, h ≤ y → y < 32 → RunIs F y (2 * (t.first.val / 2 ^ (y + 1)))
            (2 * count t (y + 1)) x.2.val[y - h]! ⦄ := by
  have hH := HEIGHT_val
  induction n with
  | zero =>
    intro r u z hz hle hc hr hu hv
    have hz : z.val = 32 := by omega
    rw [vrf.Key.from_nodes_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    rw [hz] at hr hu hv
    have e1 : t.first.val / 2 ^ 32 = 0 := Nat.div_eq_of_lt (by scalar_tac)
    have e2 : t.last.val / 2 ^ 32 = 0 := Nat.div_eq_of_lt (by scalar_tac)
    unfold count at hr
    rw [e1, e2] at hr
    exact ⟨hr, hu, hv⟩
  | succ n ih =>
    intro r u z hz hle hc hr hu hv
    rw [vrf.Key.from_nodes_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (pad.spec t ht hF z hle (by omega) r hc hr) fun p hp ↦ ?_
    have hc' := count_succ t z.val hc
    have hb : t.first.val / 2 ^ (z.val + 1) ≤ t.first.val := Nat.div_le_self _ _
    refine WP.spec_bind (above.spec t hF e z hle (by omega) _ _ (by scalar_tac) (by omega) p hp)
      fun x hx ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec u p (by have := usize_max; omega)) fun u' hu' ↦ ?_
    refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun z' hz' ↦ ?_
    have hz' : z'.val = z.val + 1 := by simpa using hz'
    refine ih x u' z' (by omega) (by omega) (hz' ▸ hc') (hz' ▸ hx) (by rw [hu']; simp; omega)
      fun y h1 h2 ↦ ?_
    rw [hu', getElem!_push]
    by_cases hy : y = z.val
    · rw [ite_eq_left (by omega), hy]; exact hp
    · rw [ite_eq_right (by omega)]; exact hv y h1 (by omega)

/-- `from_nodes` gives the key over any nodes of the height that it keeps. -/
theorem from_nodes.spec (t : vrf.Tree) (ht : t.first.val ≤ t.last.val) {F : ℕ → ℕ → Bytes}
    (h : Std.U32) (hk : t.kept = ok h) (hF : Grows t F h.val) (v : Values)
    (hv : v.val.length = count t h.val)
    (hval : ∀ j < v.val.length, bytes v.val[j]!.val = F h.val (t.first.val / 2 ^ h.val + j)) :
    vrf.Key.from_nodes t h v ⦃ k => KeyIs k F ∧ k.tree = t ∧ k.height = h ⦄ := by
  obtain ⟨h16, hc⟩ : h.val ≤ 16 ∧ count t h.val ≤ 2 ^ 16 + 1 := by
    have := kept.spec t ht
    rwa [hk, WP.spec_ok] at this
  rw [vrf.Key.from_nodes]
  simp only [dispatch.Engine.detect, bind_ok]
  refine WP.spec_bind (shr32.spec _ h (by omega)) fun i hi ↦ ?_
  simp only [lift, bind_ok]
  have hi64 := cast64 i
  refine WP.spec_bind (from_nodes_loop.spec t ht _ h.val hF (by omega) (32 - h.val)
    ⟨UScalar.cast .U64 i, v⟩ _ h (by omega) le_rfl hc ⟨by simp only; omega, hv, fun j hj ↦ hval j
      (by omega)⟩ (by simp) (fun y h1 h2 ↦ by omega)) ?_
  rintro ⟨r, u⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  refine WP.spec_bind (alloc.vec.Vec.push_spec u r (by have := usize_max; omega)) fun u' hu' ↦ ?_
  rw [WP.spec_ok]
  refine ⟨⟨ht, hk, hF, by simp only [hu', List.length_append, List.length_singleton]; omega, ?_, ?_,
    .inl (by simp)⟩, rfl, rfl⟩
  · intro z hz hz'
    simp only [hu']
    rw [getElem!_push, ite_eq_right (by simp only at hz ⊢; omega)]
    exact h3 z hz hz'
  · simp only [hu']
    rw [getElem!_push, ite_eq_left h2.symm]
    exact h1

/-- The root of a key. -/
theorem Key.root.spec {k : vrf.Key} {F : ℕ → ℕ → Bytes} (h : KeyIs k F) :
    k.root ⦃ r => bytes r.val = F 32 0 ⦄ := by
  have h16 := h.kept.1
  have hH := HEIGHT_val
  rw [vrf.Key.root]
  refine WP.spec_bind (U32.sub_spec (by scalar_tac)) fun d hd ↦ ?_
  simp only [lift, bind_ok]
  have hc := to_usize d (by scalar_tac)
  refine WP.spec_bind (vec_index.spec k.upper _ (by rw [h.length]; omega)) fun r hr ↦ ?_
  have := h.top
  rw [show 32 - k.height.val = (UScalar.cast .Usize d).val by omega, ← hr] at this
  exact Run.node.spec this 0#u64 (Nat.zero_le _) (by decide) (by decide)

/-! ## The nodes at hand -/

/-- `fill` changes only the nodes at hand, to those around the slot. -/
theorem Key.fill.spec {k : vrf.Key} {F : ℕ → ℕ → Bytes} (h : KeyIs k F) (slot : Std.U32) :
    k.fill slot ⦃ r => KeyIs r F ∧ r.tree = k.tree ∧ r.height = k.height ∧ r.engine = k.engine ∧
      (10 < k.height.val →
        LevelsAre (nodeOf k.tree) 10 k.height.val (slot.val / 2 ^ k.height.val) 1 r.near) ⦄ := by
  have h16 := h.kept.1
  have hB := BATCH_LOG_val
  rw [vrf.Key.fill]
  refine WP.spec_bind (shr32.spec _ _ (by omega)) fun i hi ↦ ?_
  simp only [lift, bind_ok]
  have hi64 := cast64 i
  by_cases hgt : k.height > vrf_lanes.BATCH_LOG
  swap
  · rw [ite_eq_right hgt, WP.spec_ok]
    exact ⟨h, rfl, rfl, rfl, fun h ↦ by scalar_tac⟩
  rw [ite_eq_left hgt]
  have hgt : 10 < k.height.val := by scalar_tac
  have h1 : (1#u64 : Std.U64).val = 1 := rfl
  have hbound : (slot.val / 2 ^ k.height.val + 1) * 2 ^ k.height.val ≤ 2 ^ 32 := by
    have e : 2 ^ 32 = 2 ^ (32 - k.height.val) * 2 ^ k.height.val := by rw [← pow_add]; congr 1; omega
    rw [e]
    refine Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 ?_))
    rw [← e]; scalar_tac
  have new : (do let i1 ← UScalar.cast .U64 i + 1#u64
                 let v ← k.tree.batches k.engine k.height (UScalar.cast .U64 i) i1
                 ok { k with near := v, near_at := UScalar.cast .U64 i }) ⦃ r => KeyIs r F ∧
      r.tree = k.tree ∧ r.height = k.height ∧ r.engine = k.engine ∧ (10 < k.height.val →
        LevelsAre (nodeOf k.tree) 10 k.height.val (slot.val / 2 ^ k.height.val) 1 r.near) ⦄ := by
    refine WP.spec_bind (U64.add_spec (by scalar_tac)) fun j hj ↦ ?_
    have hj' : j.val = slot.val / 2 ^ k.height.val + 1 := by omega
    refine WP.spec_bind (batches.spec k.tree h.range k.engine k.height _ j hgt.le (by omega)
      (by omega) (by rw [hj']; exact hbound)) fun v hv ↦ ?_
    rw [show j.val - (UScalar.cast .U64 i).val = 1 by omega] at hv
    rw [WP.spec_ok]
    exact ⟨⟨h.range, h.height, h.grows, h.length, h.upper, h.top, .inr hv⟩, rfl, rfl, rfl, fun _ ↦ by
      rwa [hi64, hi] at hv⟩
  simp only [alloc.vec.Vec.is_empty, bind_ok]
  by_cases h0 : k.near.val.length = 0
  · rw [ite_eq_left (by simpa using h0)]; exact new
  rw [ite_eq_right (by simpa using h0)]
  by_cases hne : k.near_at = UScalar.cast .U64 i
  · rw [ite_eq_right (by simp [hne]), WP.spec_ok]
    refine ⟨h, rfl, rfl, rfl, fun _ ↦ ?_⟩
    have := h.near.resolve_left h0
    rwa [hne, hi64, hi] at this
  · rw [ite_eq_left (by simp [hne])]; exact new

/-- `prepare` changes no answer, at any slot. -/
theorem Key.prepare.spec {k : vrf.Key} {F : ℕ → ℕ → Bytes} (h : KeyIs k F) (slot : Std.U32) :
    k.prepare slot ⦃ r => KeyIs r F ∧ r.tree = k.tree ⦄ := by
  rw [vrf.Key.prepare]
  by_cases h1 : slot >= k.tree.first
  · rw [ite_eq_left h1]
    by_cases h2 : slot <= k.tree.last
    · rw [ite_eq_left h2]
      exact WP.spec_mono (Key.fill.spec h slot) fun r hr ↦ ⟨hr.1, hr.2.1⟩
    · rw [ite_eq_right h2, WP.spec_ok]; exact ⟨h, rfl⟩
  · rw [ite_eq_right h1, WP.spec_ok]; exact ⟨h, rfl⟩

/-! ## One proof -/

theorem sibling_div (i d : ℕ) (h : 0 < d) : (i ^^^ 1) / 2 ^ d = i / 2 ^ d := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have e : (i ^^^ 1) / 2 = i / 2 := by rw [Nat.xor_div_two]; simp
  rw [Nat.succ_eq_add_one, pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, e]

/-- `out` starts with `pre` and the first `z` values. -/
def WrittenAt (pre : Bytes) (G : ℕ → Bytes) (out : Array Std.U8 1320#usize) (z : ℕ) : Prop :=
  bytes (out.val.take (40 + z * 40)) = pre ++ ((List.range z).map G).flatten

/-- Writing `G z` at its place gives one more value. -/
theorem WrittenAt.succ {pre : Bytes} {G : ℕ → Bytes} {out out' : Array Std.U8 1320#usize} {z : ℕ}
    {x : Value} (h : WrittenAt pre G out z) (hz : z < 32) (hx : bytes x.val = G z)
    (ho : out'.val = out.val.setSlice! (40 + z * 40) x.val) : WrittenAt pre G out' (z + 1) := by
  have hl : x.val.length = 40 := by simp
  have := SignVerify.take_setSlice out.val x.val (40 + z * 40) (by simp; omega)
  rw [hl] at this
  rw [WrittenAt, ho, Nat.succ_mul, ← Nat.add_assoc, this, bytes_append, h, hx, List.range_succ,
    List.map_append, List.flatten_append, List.append_assoc]
  simp

/-- The sibling of height `z` in a proof: below the height that a key keeps from the seed, above it from
the nodes that the key holds. -/
def siblingOf (k : vrf.Key) (F : ℕ → ℕ → Bytes) (slot z : ℕ) : Bytes :=
  (if z < k.height.val then nodeOf k.tree else F) z (slot / 2 ^ z ^^^ 1)

theorem proof_loop.spec {k : vrf.Key} {F : ℕ → ℕ → Bytes} (h : KeyIs k F) (slot : Std.U32)
    (h1 : k.tree.first.val ≤ slot.val) (h2 : slot.val ≤ k.tree.last.val) (low : Std.U32)
    (hlow : low.val = min k.height.val 10) (levels : alloc.vec.Vec vrf.Run)
    (hlev : LevelsAre (nodeOf k.tree) 0 low.val (slot.val / 2 ^ low.val) 1 levels)
    (hnear : 10 < k.height.val →
      LevelsAre (nodeOf k.tree) 10 k.height.val (slot.val / 2 ^ k.height.val) 1 k.near)
    (pre : Bytes) (n : ℕ) :
    ∀ (out : Array Std.U8 1320#usize) (z : Std.U32), z.val + n = 32 →
      WrittenAt pre (siblingOf k F slot.val) out z.val →
      vrf.Key.proof_loop k.height k.upper k.near slot low levels out z ⦃ r =>
        bytes r.val = pre ++ ((List.range 32).map (siblingOf k F slot.val)).flatten ⦄ := by
  have hH := HEIGHT_val
  have hB := BATCH_LOG_val
  have hV : vrf_lanes.VALUE_LEN.val = 40 := by rw [vrf_lanes.VALUE_LEN]; rfl
  have h16 := h.kept.1
  have hcnt := h.kept.2
  -- A sibling is below the node that the levels are below.
  have inside (top z : ℕ) (hz : z < top) :
      slot.val / 2 ^ top * 2 ^ (top - z) ≤ slot.val / 2 ^ z ^^^ 1 ∧
        slot.val / 2 ^ z ^^^ 1 < (slot.val / 2 ^ top + 1) * 2 ^ (top - z) := by
    have e : slot.val / 2 ^ top = (slot.val / 2 ^ z ^^^ 1) / 2 ^ (top - z) := by
      rw [sibling_div _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_cancel' hz.le]
    rw [e]
    exact ⟨Nat.div_mul_le_self _ _, by
      rw [Nat.succ_mul, Nat.mul_comm]; exact Nat.lt_mul_div_succ _ (Nat.two_pow_pos _)⟩
  induction n with
  | zero =>
    intro out z hz hw
    rw [vrf.Key.proof_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    have hz : z.val = 32 := by omega
    rw [WrittenAt, hz, List.take_of_length_le (by simp)] at hw
    exact hw
  | succ n ih =>
    intro out z hz hw
    rw [vrf.Key.proof_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (shr32.spec _ _ (by omega)) fun i hi ↦ ?_
    simp only [lift, bind_ok]
    have hsib : (UScalar.cast .U64 i ^^^ 1#u64).val = slot.val / 2 ^ z.val ^^^ 1 := by
      rw [UScalar.val_xor, cast64, hi]; rfl
    generalize UScalar.cast .U64 i ^^^ 1#u64 = sib at hsib ⊢
    refine WP.spec_bind (Pₘ := fun x : Value ↦ bytes x.val = siblingOf k F slot.val z.val) ?_
      fun x hx ↦ ?_
    · by_cases c1 : z < low
      · have c1' : z.val < low.val := by scalar_tac
        rw [ite_eq_left c1]
        have hc := to_usize z (by omega)
        obtain ⟨b1, b2⟩ := inside low.val z.val c1'
        have hp : 2 ^ (low.val - z.val) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
        have := hlev.node (UScalar.cast .Usize z) sib (by omega) (by rw [hc, Nat.zero_add, hsib]; exact b1)
          (by rw [hc, Nat.zero_add, hsib]; exact b2) (by rw [hc, Nat.zero_add]; omega)
        rw [hc, Nat.zero_add, hsib] at this
        refine WP.spec_bind this fun r hr ↦ WP.spec_mono hr fun x hx ↦ ?_
        rw [hx, siblingOf, ite_eq_left (by omega)]
      rw [ite_eq_right c1]
      have c1 : low.val ≤ z.val := by scalar_tac
      by_cases c2 : z < k.height
      · have c2' : z.val < k.height.val := by scalar_tac
        rw [ite_eq_left c2]
        refine WP.spec_bind (U32.sub_spec (by omega)) fun d hd ↦ ?_
        have hc := to_usize d (by omega)
        have hd : 10 + (UScalar.cast .Usize d).val = z.val := by omega
        obtain ⟨b1, b2⟩ := inside k.height.val z.val c2'
        have hp : 2 ^ (k.height.val - z.val) ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
        have := (hnear (by omega)).node (UScalar.cast .Usize d) sib (by omega)
          (by rw [hd, hsib]; exact b1) (by rw [hd, hsib]; exact b2) (by rw [hd]; omega)
        rw [hd, hsib] at this
        refine WP.spec_bind this fun r hr ↦ WP.spec_mono hr fun x hx ↦ ?_
        rw [hx, siblingOf, ite_eq_left c2']
      · have c2' : k.height.val ≤ z.val := by scalar_tac
        rw [ite_eq_right c2]
        refine WP.spec_bind (U32.sub_spec (by omega)) fun d hd ↦ ?_
        have hc := to_usize d (by omega)
        refine WP.spec_bind (vec_index.spec k.upper _ (by rw [h.length]; omega)) fun r hr ↦ ?_
        have hrun := h.upper z.val c2' (by omega)
        rw [show z.val - k.height.val = (UScalar.cast .Usize d).val by omega, ← hr] at hrun
        have e := sibling_div (slot.val / 2 ^ z.val) 1 (by decide)
        rw [pow_one, Nat.div_div_eq_div_mul, ← pow_succ] at e
        have b1 := Nat.div_le_div_right (c := 2 ^ (z.val + 1)) h1
        have b2 := Nat.div_le_div_right (c := 2 ^ (z.val + 1)) h2
        have hc2 : count k.tree (z.val + 1) ≤ 2 ^ 16 + 1 := by
          have (j : ℕ) : count k.tree (k.height.val + j) ≤ 2 ^ 16 + 1 := by
            induction j with
            | zero => exact hcnt
            | succ j ih => exact count_succ _ _ ih
          have := this (z.val + 1 - k.height.val)
          rwa [Nat.add_sub_cancel' (by omega)] at this
        have hcdef : count k.tree (z.val + 1) = k.tree.last.val / 2 ^ (z.val + 1) -
          k.tree.first.val / 2 ^ (z.val + 1) + 1 := rfl
        refine WP.spec_mono (Run.node.spec hrun sib (by omega) (by omega) (by omega)) fun x hx ↦ ?_
        rw [hx, siblingOf, ite_eq_right (by omega), hsib]
    have hcz := to_usize z (by omega)
    have h1' : (1#usize : Std.Usize).val = 1 := rfl
    have hm := usize_max
    refine WP.spec_bind (Usize.add_spec (by omega)) fun a ha ↦ ?_
    refine WP.spec_bind (Usize.mul_spec (by rw [hV]; omega)) fun b hb ↦ ?_
    have hb : b.val = 40 + z.val * 40 := by rw [hb, hV]; omega
    refine WP.spec_bind (Usize.add_spec (by rw [hV]; omega)) fun c hc ↦ ?_
    rw [hV] at hc
    refine WP.spec_bind (Array.index_mut_SliceIndexRangeUsizeSlice.step out _ (by scalar_tac)
      (by simp; scalar_tac)) fun (s, back) hs ↦ ?_
    obtain ⟨-, hsl, hback⟩ := hs
    refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _
      (by rw [hsl, Array.length_to_slice]; simp; omega)) fun c1 hc1 ↦ ?_
    subst hc1
    refine WP.spec_bind (U32.add_spec (by scalar_tac)) fun z' hz' ↦ ?_
    have hz' : z'.val = z.val + 1 := by simpa using hz'
    refine ih _ z' (by omega) ?_
    rw [hz']
    refine hw.succ (by omega) hx ?_
    rw [hback, ← hb]
    simp

theorem first_copy {α : Type} (l x : List α) (hl : 40 ≤ l.length) (hx : x.length = 40) :
    (l.setSlice! 0 x).take 40 = x := by
  have := SignVerify.take_setSlice l x 0 (by omega)
  simpa [hx] using this

/-- A proof: the secret, then the siblings. -/
theorem Key.proof.spec {k : vrf.Key} {F : ℕ → ℕ → Bytes} (h : KeyIs k F) (slot : Std.U32)
    (h1 : k.tree.first.val ≤ slot.val) (h2 : slot.val ≤ k.tree.last.val) :
    k.proof slot ⦃ r => KeyIs r.2 F ∧ r.2.tree = k.tree ∧
      bytes r.1.val = secret (bytes k.tree.seed.val) slot.val ++
        ((List.range 32).map (siblingOf k F slot.val)).flatten ⦄ := by
  have hB := BATCH_LOG_val
  have hV : vrf_lanes.VALUE_LEN.val = 40 := by rw [vrf_lanes.VALUE_LEN]; rfl
  have h16 := h.kept.1
  rw [vrf.Key.proof]
  refine WP.spec_bind (Key.fill.spec h slot) fun k' ⟨hk', ht, hh, he, hnear⟩ ↦ ?_
  rw [← ht] at h1 h2 hnear
  rw [← hh] at hnear h16
  have hsib : siblingOf k F slot.val = siblingOf k' F slot.val := by
    funext z; rw [siblingOf, siblingOf, ht, hh]
  rw [hsib, ← ht]
  refine WP.spec_bind (Pₘ := fun x : Std.U32 ↦ x.val = min k'.height.val 10) ?_ fun low hlow ↦ ?_
  · by_cases c : k'.height < vrf_lanes.BATCH_LOG
    · rw [ite_eq_left c, WP.spec_ok]; scalar_tac
    · rw [ite_eq_right c, WP.spec_ok]; scalar_tac
  refine WP.spec_bind (shr32.spec _ _ (by omega)) fun i hi ↦ ?_
  simp only [lift, bind_ok]
  have hi64 := cast64 i
  have hs64 := cast64 slot
  have hle : slot.val / 2 ^ low.val * 2 ^ low.val ≤ slot.val := Nat.div_mul_le_self _ _
  have hmod := Nat.div_add_mod' slot.val (2 ^ low.val)
  have hlt := Nat.mod_lt slot.val (Nat.two_pow_pos low.val)
  have hp : 2 ^ low.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) (by omega)
  refine WP.spec_bind (shl64.spec _ low (by omega) (by rw [hi64, hi]; scalar_tac)) fun a ha ↦ ?_
  rw [hi64, hi] at ha
  refine WP.spec_bind (U64.sub_spec (by omega)) fun d hd ↦ ?_
  have hd' : d.val = slot.val % 2 ^ low.val := by omega
  have hc := to_usize d (by omega)
  have hbound : (slot.val / 2 ^ low.val + 1) * 2 ^ low.val ≤ 2 ^ 32 := by
    have e : 2 ^ 32 = 2 ^ (32 - low.val) * 2 ^ low.val := by rw [← pow_add]; congr 1; omega
    rw [e]
    refine Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 ?_))
    rw [← e]; scalar_tac
  refine WP.spec_bind (tree_leaves.spec k'.tree hk'.range _ low _ _ (by omega)
    (by rw [hi64, hi]; exact hbound) (by omega)) ?_
  rintro ⟨x, levels⟩ ⟨hx, hlev⟩
  rw [hi64, hi] at hx hlev
  rw [hc, hd', hmod] at hx
  generalize Array.repeat 1320#usize 0#u8 = zero
  refine WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice _ _ (by simp [hV]))
    fun (s, back) hs ↦ ?_
  obtain ⟨-, hsl, hback⟩ := hs
  refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _
    (by rw [hsl, Array.length_to_slice]; simp [hV])) fun c1 hc1 ↦ ?_
  subst hc1
  refine WP.spec_bind (proof_loop.spec hk' slot h1 h2 low hlow levels hlev hnear
    (secret (bytes k'.tree.seed.val) slot.val) 32 _ 0#u32 rfl ?_) fun out hout ↦ ?_
  · rw [WrittenAt, hback]
    rw [← hx]
    simpa using congrArg bytes (first_copy zero.val x.val (by simp) (by simp))
  · exact (WP.spec_ok _).2 ⟨hk', rfl, hout⟩

/-! ## The key of a finished key generation -/

/-- A key: that of the seed over these slots. -/
structure KeyHolds (k : vrf.Key) (seed : Array Std.U8 32#usize) (first last : Std.U32) : Prop where
  tree : k.tree = ⟨seed, first, last⟩
  holds : KeyIs k (nodeOf k.tree)

theorem KeyHolds.range {k : vrf.Key} {seed : Array Std.U8 32#usize} {first last : Std.U32}
    (h : KeyHolds k seed first last) : first.val ≤ last.val := by
  have := h.holds.range
  rwa [h.tree] at this

/-- The tree above any nodes `f` of height `h`. -/
def grown (t : vrf.Tree) (h : ℕ) (f : ℕ → Bytes) : ℕ → ℕ → Bytes
  | 0, i => if Covers t 0 i then f i else surrogate (bytes t.seed.val) i 0
  | z + 1, i => if Covers t (z + 1) i then
      (if z + 1 = h then f i else node (grown t h f z (2 * i)) (grown t h f z (2 * i + 1)))
    else surrogate (bytes t.seed.val) i (z + 1)

theorem grows_grown (t : vrf.Tree) (h : ℕ) (f : ℕ → Bytes) : Grows t (grown t h f) h := by
  refine ⟨fun z _ i hc ↦ ?_, fun z hz i hc ↦ ?_⟩
  · cases z <;> rw [grown, ite_eq_right hc]
  · rw [grown, ite_eq_left hc, ite_eq_right (by omega)]

theorem grown_at (t : vrf.Tree) (h : ℕ) (f : ℕ → Bytes) (i : ℕ) (hc : Covers t h i) :
    grown t h f h i = f i := by
  cases h
  · rw [grown, ite_eq_left hc]
  · rw [grown, ite_eq_left hc, ite_eq_left rfl]

/-- Any nodes of a height are part of some tree above them, of the key's tree if they are right. -/
theorem some_tree (t : vrf.Tree) (ht : t.first.val ≤ t.last.val) (h : ℕ) (v : Values)
    (hv : v.val.length = count t h) :
    ∃ F, Grows t F h ∧ (∀ j < v.val.length, bytes v.val[j]!.val = F h (t.first.val / 2 ^ h + j)) ∧
      ((∀ j < v.val.length, bytes v.val[j]!.val = nodeOf t h (t.first.val / 2 ^ h + j)) →
        F = nodeOf t) := by
  by_cases right : ∀ j < v.val.length, bytes v.val[j]!.val = nodeOf t h (t.first.val / 2 ^ h + j)
  · exact ⟨nodeOf t, grows_node ht h, right, fun _ ↦ rfl⟩
  · refine ⟨grown t h fun i ↦ bytes v.val[i - t.first.val / 2 ^ h]!.val, grows_grown _ _ _,
      fun j hj ↦ ?_, fun h ↦ absurd h right⟩
    have hle := Nat.div_le_div_right (c := 2 ^ h) ht
    rw [hv, count] at hj
    rw [grown_at _ _ _ _ ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

/-- `finish` gives a key from any nodes, over some tree above them: over the key's tree if they are right.
`none` exactly if there are nodes left to make. -/
theorem Keygen.finish.any (seed : Array Std.U8 32#usize) (first last : Std.U32) (g : vrf.Keygen)
    (hg : KeygenOk g seed first last) :
    g.finish ⦃ o => if g.nodes.val.length = count g.tree g.height.val then
      ∃ k F, o = some k ∧ k.tree = g.tree ∧ KeyIs k F ∧ (KeygenHolds g seed first last → F = nodeOf g.tree)
      else o = none ⦄ := by
  have hr : g.tree.first.val ≤ g.tree.last.val := by rw [hg.tree]; exact hg.range
  have hf : g.tree.first = first := by rw [hg.tree]
  have hlen := hg.length
  have h0 : (0#usize : Std.Usize).val = 0 := rfl
  rw [vrf.Keygen.finish, vrf.Keygen.key]
  refine WP.spec_bind (Pₘ := fun x ↦ if g.nodes.val.length = count g.tree g.height.val then
    ∃ k F, x.1 = some k ∧ k.tree = g.tree ∧ KeyIs k F ∧
      (KeygenHolds g seed first last → F = nodeOf g.tree) else x.1 = none) ?_
    fun x hx ↦ (WP.spec_ok _).2 hx
  refine WP.spec_bind (Keygen.left.spec hg) fun n hn ↦ ?_
  by_cases hd : g.nodes.val.length = count g.tree g.height.val
  · rw [ite_eq_right (by scalar_tac)]
    simp only [hd, ite_true, core.mem.replace]
    obtain ⟨F, hF, hF1, hF2⟩ := some_tree g.tree hr g.height.val g.nodes hd
    refine WP.spec_bind (from_nodes.spec g.tree hr g.height hg.height hF g.nodes hd hF1)
      fun k ⟨h1, h2, h3⟩ ↦ ?_
    refine (WP.spec_ok _).2 ⟨k, F, rfl, h2, h1, fun h ↦ hF2 ?_⟩
    have := h.nodes
    rwa [← hf] at this
  · rw [ite_eq_left (by scalar_tac), WP.spec_ok]
    simp only [hd, ite_false]

/-- `Keygen::finish` gives the key, and `none` exactly if there are nodes left to make. -/
theorem Keygen.finish.spec (seed : Array Std.U8 32#usize) (first last : Std.U32) (g : vrf.Keygen)
    (hg : KeygenHolds g seed first last) :
    g.finish ⦃ o => if g.nodes.val.length = count g.tree g.height.val then
      ∃ k, o = some k ∧ KeyHolds k seed first last else o = none ⦄ := by
  refine WP.spec_mono (Keygen.finish.any seed first last g hg.toKeygenOk) fun o ho ↦ ?_
  split_ifs at ho ⊢ with h
  · obtain ⟨k, F, rfl, ht, hk, hF⟩ := ho
    exact ⟨k, rfl, ht.trans hg.tree, by rw [ht, ← hF hg]; exact hk⟩
  · exact ho

/-- The root of a key is the specification's public key. -/
theorem Key.root_spec {k : vrf.Key} {seed : Array Std.U8 32#usize} {first last : Std.U32}
    (h : KeyHolds k seed first last) :
    k.root ⦃ r => bytes r.val = publicKeyBytes (bytes seed.val) first.val last.val ⦄ := by
  refine WP.spec_mono (Key.root.spec h.holds) fun r hr ↦ ?_
  rw [hr, h.tree]; rfl

theorem Key.proof_spec {k : vrf.Key} {seed : Array Std.U8 32#usize} {first last : Std.U32}
    (h : KeyHolds k seed first last) (slot : Std.U32) (h1 : first.val ≤ slot.val)
    (h2 : slot.val ≤ last.val) :
    k.proof slot ⦃ r => KeyHolds r.2 seed first last ∧
      bytes r.1.val = proveBytes (bytes seed.val) first.val last.val slot.val ⦄ := by
  have hf : k.tree.first = first := by rw [h.tree]
  have hl : k.tree.last = last := by rw [h.tree]
  have hs : k.tree.seed = seed := by rw [h.tree]
  refine WP.spec_mono (Key.proof.spec h.holds slot (by rwa [hf]) (by rwa [hl])) fun r ⟨hk', ht, hp⟩ ↦ ?_
  refine ⟨⟨ht.trans h.tree, by rwa [ht]⟩, ?_⟩
  rw [hp, proveBytes, siblingPath, hs]
  congr 3
  funext z
  rw [siblingOf, ite_self, nodeOf, hs, hf, hl, Nat.shiftRight_eq_div_pow]

/-- `Key::prove` gives the specification's proof of a slot of the key, and `none` for any other. -/
theorem Key.prove.spec {k : vrf.Key} {seed : Array Std.U8 32#usize} {first last : Std.U32}
    (h : KeyHolds k seed first last) (slot : Std.U32) :
    k.prove slot ⦃ r => KeyHolds r.2 seed first last ∧
      if first.val ≤ slot.val ∧ slot.val ≤ last.val then
        ∃ p, r.1 = some p ∧ bytes p.val = proveBytes (bytes seed.val) first.val last.val slot.val
      else r.1 = none ⦄ := by
  have hf : k.tree.first = first := by rw [h.tree]
  have hl : k.tree.last = last := by rw [h.tree]
  rw [vrf.Key.prove, hf, hl]
  by_cases h1 : slot < first
  · have : ¬ (first.val ≤ slot.val ∧ slot.val ≤ last.val) := by scalar_tac
    rw [ite_eq_left h1, WP.spec_ok, ite_eq_right this]
    exact ⟨h, rfl⟩
  rw [ite_eq_right h1]
  by_cases h2 : slot > last
  · have : ¬ (first.val ≤ slot.val ∧ slot.val ≤ last.val) := by scalar_tac
    rw [ite_eq_left h2, WP.spec_ok, ite_eq_right this]
    exact ⟨h, rfl⟩
  have hin : first.val ≤ slot.val ∧ slot.val ≤ last.val := by scalar_tac
  rw [ite_eq_right h2]
  simp only [hin, and_self, ite_true]
  refine WP.spec_bind (Key.proof_spec h slot hin.1 hin.2) fun (p, k') ⟨hk', hp⟩ ↦ ?_
  exact (WP.spec_ok _).2 ⟨hk', p, rfl, hp⟩

/-- `Key::prove` answers for any nodes, and changes them for none. -/
theorem Key.prove.any {k : vrf.Key} {F : ℕ → ℕ → Bytes} (h : KeyIs k F) (slot : Std.U32) :
    k.prove slot ⦃ r => KeyIs r.2 F ∧ r.2.tree = k.tree ∧
      (r.1 = none ↔ ¬ (k.tree.first.val ≤ slot.val ∧ slot.val ≤ k.tree.last.val)) ⦄ := by
  rw [vrf.Key.prove]
  by_cases h1 : slot < k.tree.first
  · rw [ite_eq_left h1, WP.spec_ok]
    exact ⟨h, rfl, by simp only [true_iff]; scalar_tac⟩
  rw [ite_eq_right h1]
  by_cases h2 : slot > k.tree.last
  · rw [ite_eq_left h2, WP.spec_ok]
    exact ⟨h, rfl, by simp only [true_iff]; scalar_tac⟩
  rw [ite_eq_right h2]
  have hin : k.tree.first.val ≤ slot.val ∧ slot.val ≤ k.tree.last.val := by constructor <;> scalar_tac
  refine WP.spec_bind (Key.proof.spec h slot hin.1 hin.2) fun (p, k') ⟨hk', ht, _⟩ ↦ ?_
  exact (WP.spec_ok _).2 ⟨hk', ht, by simp [hin]⟩

/-- `Key::prepare` changes no answer. -/
theorem Key.prepare_spec {k : vrf.Key} {seed : Array Std.U8 32#usize} {first last : Std.U32}
    (h : KeyHolds k seed first last) (slot : Std.U32) :
    k.prepare slot ⦃ r => KeyHolds r seed first last ⦄ :=
  WP.spec_mono (Key.prepare.spec h.holds slot) fun r hr ↦ ⟨hr.2.trans h.tree, by rw [hr.2]; exact hr.1⟩

end libxmss.Proofs.Vrf
