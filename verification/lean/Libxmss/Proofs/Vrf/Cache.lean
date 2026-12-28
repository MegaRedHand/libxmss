import EthVRF.Proofs.Correctness
import Libxmss.Proofs.Vrf.Public

/-! # leanVRF: a key as bytes, and back -/

open Aeneas Aeneas.Std Result
open leanXMSS libxmss.Proofs.Hash
open leanXMSS.Spec (Bytes)
open LeanVrf hiding Bytes

namespace libxmss.Proofs.Vrf

/-- The cache: the first and the last slot, then the nodes of height `z` above slots of the range. -/
def cacheOf (t : vrf.Tree) (z : ℕ) (f : ℕ → Bytes) : Bytes :=
  littleEndian 4 t.first.val ++ littleEndian 4 t.last.val ++
    ((List.range (count t z)).map fun j ↦ f (t.first.val / 2 ^ z + j)).flatten

/-- The cache of the specification's key. -/
def cacheBytes (t : vrf.Tree) (z : ℕ) : Bytes := cacheOf t z (nodeOf t z)

theorem le4 (x : Std.U32) : bytes (core.num.U32.to_le_bytes x).val = littleEndian 4 x.val := by
  have e : UScalar.cast .U32 (UScalar.cast .U64 x) = x := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by rw [cast64]; scalar_tac), cast64]
  have h := u32_to_le_bytes (UScalar.cast .U64 x)
  rw [e, ← u64_to_le_bytes, le8, cast64] at h
  rw [h, littleEndian, littleEndian, ← List.map_take, List.take_range]
  rfl

theorem from_to_le (x : Std.U32) : core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  have e : ((core.num.U32.to_le_bytes x).val.map U8.bv) = x.bv.toLEBytes := by
    simp only [core.num.U32.to_le_bytes, Array.from_val, List.map_map]
    exact List.map_id _
  apply UScalar.eq_of_val_eq
  change (((BitVec.fromLEBytes ((core.num.U32.to_le_bytes x).val.map U8.bv)).cast
    (by simp)) : BitVec 32).toNat = x.bv.toNat
  rw [BitVec.toNat_cast, e, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

/-- Four bytes that spell a number are read as that number. -/
theorem read_le (a : Array Std.U8 4#usize) (x : Std.U32) (h : bytes a.val = littleEndian 4 x.val) :
    core.num.U32.from_le_bytes a = x := by
  rw [← le4] at h
  rw [show a = core.num.U32.to_le_bytes x from (Array.eq_iff _ _).2 (bytes_injective h), from_to_le]

theorem extend.spec (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8)
    (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  rw [alloc.vec.Vec.extend_from_slice, dite_eq_left h]
  refine WP.spec_bind (List.clone_spec (l := s.val) fun x _ ↦ rfl) fun s' hs' ↦ ?_
  simp [hs']

/-- `to_bytes` gives the nodes that the key has, whatever they are. -/
theorem Key.to_bytes.any {k : vrf.Key} {F : ℕ → ℕ → Bytes} (hk : KeyIs k F) :
    k.to_bytes ⦃ r => bytes r.val = cacheOf k.tree k.height.val (F k.height.val) ⦄ := by
  obtain ⟨h16, hcnt⟩ := hk.kept
  have hr := hk.range
  have hm := usize_max
  have h0' : (0#usize : Std.Usize).val = 0 := rfl
  have hcdef : count k.tree k.height.val =
    k.tree.last.val / 2 ^ k.height.val - k.tree.first.val / 2 ^ k.height.val + 1 := rfl
  have hle := Nat.div_le_div_right (c := 2 ^ k.height.val) hr
  have hlast : k.tree.last.val / 2 ^ k.height.val ≤ k.tree.last.val := Nat.div_le_self _ _
  -- `upper[0]` has every node of the height above slots of the range.
  have hnode (i : Std.U64) (h1 : k.tree.first.val / 2 ^ k.height.val ≤ i.val)
      (h2 : i.val ≤ k.tree.last.val / 2 ^ k.height.val) :
      k.upper.val[0]!.node i ⦃ x => bytes x.val = F k.height.val i.val ⦄ := by
    have := hk.upper k.height.val le_rfl (by omega)
    rw [Nat.sub_self] at this
    have hc := count_succ _ _ hcnt
    unfold count at this hc
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this hc
    exact Run.node.spec this i (by omega) (by omega) (by omega)
  have loop (n : ℕ) : ∀ (v : alloc.vec.Vec Std.U8) (i : Std.U64),
      i.val + n = k.tree.last.val / 2 ^ k.height.val + 1 →
      k.tree.first.val / 2 ^ k.height.val ≤ i.val → v.val.length + 40 * n ≤ 2 ^ 32 - 1 →
      vrf.Key.to_bytes_loop k.tree.last k.height k.upper v i ⦃ r => bytes r.val = bytes v.val ++
        ((List.range n).map fun j ↦ F k.height.val (i.val + j)).flatten ⦄ := by
    induction n with
    | zero =>
      intro v i hi h1 hv
      rw [vrf.Key.to_bytes_loop]
      refine WP.spec_bind (shr32.spec _ _ (by omega)) fun a ha ↦ ?_
      simp only [lift, bind_ok]
      have := cast64 a
      rw [ite_eq_right (by scalar_tac), WP.spec_ok]
      simp
    | succ n ih =>
      intro v i hi h1 hv
      rw [vrf.Key.to_bytes_loop]
      refine WP.spec_bind (shr32.spec _ _ (by omega)) fun a ha ↦ ?_
      simp only [lift, bind_ok]
      have := cast64 a
      rw [ite_eq_left (by scalar_tac)]
      refine WP.spec_bind (vec_index.spec k.upper 0#usize (by rw [hk.length]; omega)) fun r hr' ↦ ?_
      rw [h0'] at hr'
      subst hr'
      refine WP.spec_bind (hnode i h1 (by omega)) fun x hx ↦ ?_
      refine WP.spec_bind (extend.spec v _ (by rw [to_slice_val]; simp; omega)) fun v' hv' ↦ ?_
      rw [to_slice_val] at hv'
      refine WP.spec_bind (U64.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
      have hi' : i'.val = i.val + 1 := by simpa using hi'
      refine WP.spec_mono (ih v' i' (by omega) (by omega) (by rw [hv']; simp; omega)) fun r hr' ↦ ?_
      rw [hr', hv', bytes_append, hx, List.range_succ_eq_map, List.map_cons, List.flatten_cons,
        List.append_assoc, List.map_map, Nat.add_zero, hi']
      refine congrArg (fun l ↦ bytes v.val ++ (F k.height.val i.val ++ List.flatten l)) ?_
      refine List.map_congr_left fun j _ ↦ ?_
      rw [Function.comp, Nat.succ_eq_add_one]
      congr 1; omega
  rw [vrf.Key.to_bytes]
  simp only [lift, bind_ok]
  refine WP.spec_bind (extend.spec _ _ (by rw [to_slice_val]; simp; omega)) fun v1 h1 ↦ ?_
  refine WP.spec_bind (extend.spec _ _ (by rw [to_slice_val, h1, to_slice_val]; simp; omega))
    fun v2 h2 ↦ ?_
  refine WP.spec_bind (shr32.spec _ _ (by omega)) fun i hi ↦ ?_
  have hi64 := cast64 i
  simp only [to_slice_val, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at h1 h2
  refine WP.spec_mono (loop (count k.tree k.height.val) v2 _ (by omega) (by omega)
    (by rw [h2, h1]; simp; omega)) fun r hr' ↦ ?_
  rw [hr', h2, h1, bytes_append, le4, le4, cacheOf, hi64, hi]

/-- `to_bytes` gives the cache. -/
theorem Key.to_bytes.spec {k : vrf.Key} {seed : Array Std.U8 32#usize} {first last : Std.U32}
    (h : KeyHolds k seed first last) :
    k.to_bytes ⦃ r => bytes r.val = cacheBytes k.tree k.height.val ⦄ :=
  Key.to_bytes.any h.holds

/-! ## Reading a cache -/

theorem read_loop.spec (b : Slice Std.U8) (c : Std.Usize) (hc : c.val ≤ 2 ^ 16 + 1)
    (hb : b.length = 8 + 40 * c.val) (n : ℕ) :
    ∀ (v : Values) (i : Std.Usize), i.val + n = c.val → v.val.length = i.val →
      (∀ j < i.val, bytes v.val[j]!.val = ((bytes b.val).drop (8 + 40 * j)).take 40) →
      vrf.Key.read_loop b c v i ⦃ r => r.val.length = c.val ∧
        ∀ j < c.val, bytes r.val[j]!.val = ((bytes b.val).drop (8 + 40 * j)).take 40 ⦄ := by
  have hV : vrf_lanes.VALUE_LEN.val = 40 := by rw [vrf_lanes.VALUE_LEN]; rfl
  have h8 : (8#usize : Std.Usize).val = 8 := rfl
  have hm := usize_max
  induction n with
  | zero =>
    intro v i hi hv h
    rw [vrf.Key.read_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨by omega, fun j hj ↦ h j (by omega)⟩
  | succ n ih =>
    intro v i hi hv h
    rw [vrf.Key.read_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (Usize.mul_spec (by rw [hV]; omega)) fun a ha ↦ ?_
    rw [hV] at ha
    refine WP.spec_bind (Usize.add_spec (by omega)) fun a' ha' ↦ ?_
    refine WP.spec_bind (value_at.spec b a' (by omega)) fun x hx ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec v x (by omega)) fun v' hv' ↦ ?_
    refine WP.spec_bind (Usize.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
    have hi' : i'.val = i.val + 1 := by simpa using hi'
    refine ih v' i' (by omega) (by rw [hv']; simp; omega) fun j hj ↦ ?_
    rw [hv', getElem!_push]
    by_cases hj' : j = v.val.length
    · rw [ite_eq_left hj', hx, ha', ha, h8, hj', hv]
    · rw [ite_eq_right hj', h j (by omega)]

/-- One of many values of 40 bytes. -/
theorem chunk (f : ℕ → Bytes) (hf : ∀ i, (f i).length = 40) (n j : ℕ) (hj : j < n) (s : ℕ := 0) :
    ((((List.range n).map fun i ↦ f (s + i)).flatten).drop (40 * j)).take 40 = f (s + j) := by
  induction j generalizing n s with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, Nat.mul_zero, List.drop_zero]
    exact List.take_left' (hf _)
  | succ j ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hj))
    have e : (((List.range n).map Nat.succ).map fun i ↦ f (s + i)) =
        (List.range n).map fun i ↦ f (s + 1 + i) := by
      rw [List.map_map]
      refine List.map_congr_left fun i _ ↦ ?_
      rw [Function.comp, Nat.succ_eq_add_one]; congr 1; omega
    rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, Nat.mul_succ, Nat.add_comm,
      ← List.drop_drop, List.drop_left' (hf _), e, ih n (by omega) (s + 1)]
    congr 1; omega

/-- The proof that a key with the nodes `F` gives of a slot. -/
def proofOf (k : vrf.Key) (F : ℕ → ℕ → Bytes) (slot : ℕ) : Bytes :=
  secret (bytes k.tree.seed.val) slot ++ ((List.range 32).map (siblingOf k F slot)).flatten

/-- `from_bytes` never fails, whatever the bytes. A key that it gives has the root `root`, and valid proofs of
its first and its last slot. From the cache of a key it gives that key. -/
theorem Key.from_bytes.spec (seed : Array Std.U8 32#usize) (root : Value) (b : Slice Std.U8) :
    vrf.Key.from_bytes seed root b ⦃ o =>
      (∀ k, o = some k → k.tree.seed = seed ∧ ∃ F, KeyIs k F ∧ F 32 0 = bytes root.val ∧
        ∀ slot, slot = k.tree.first ∨ slot = k.tree.last →
          verifyBytes (bytes root.val) (word (UScalar.cast .U64 slot)) (proofOf k F slot.val) = true) ∧
      ∀ k first last, KeyHolds k seed first last → bytes b.val = cacheBytes k.tree k.height.val →
        bytes root.val = publicKeyBytes (bytes seed.val) first.val last.val →
        ∃ k', o = some k' ∧ KeyHolds k' seed first last ⦄ := by
  rw [vrf.Key.from_bytes, vrf.Key.read]
  have hm := usize_max
  have hV : vrf_lanes.VALUE_LEN.val = 40 := by rw [vrf_lanes.VALUE_LEN]; rfl
  have h8 : (8#usize : Std.Usize).val = 8 := rfl
  have hbl : (bytes b.val).length = b.length := by simp [bytes]
  have hlen (t : vrf.Tree) (z : ℕ) : (cacheBytes t z).length = 8 + 40 * count t z := by
    have hn (z i : ℕ) : (nodeOf t z i).length = 40 := by
      cases z <;> rw [nodeOf, treeNode] <;> split <;> exact shake40_length _
    simp only [cacheBytes, cacheOf, littleEndian, List.length_append, List.length_map, List.length_range,
      List.length_flatten, List.map_map, Function.comp_def, hn, List.map_const', List.sum_replicate,
      smul_eq_mul]
    omega
  by_cases hs : Slice.len b < 8#usize
  · rw [ite_eq_left hs, WP.spec_ok]
    refine ⟨by simp, fun k _ _ _ h _ ↦ ?_⟩
    have := hlen k.tree k.height.val
    rw [← h, hbl] at this
    scalar_tac
  rw [ite_eq_right hs]
  have hs : 8 ≤ b.length := by scalar_tac
  refine WP.spec_bind (Slice.index_usize_spec b 0#usize (by scalar_tac)) fun b0 h0 ↦ ?_
  refine WP.spec_bind (Slice.index_usize_spec b 1#usize (by scalar_tac)) fun b1 h1 ↦ ?_
  refine WP.spec_bind (Slice.index_usize_spec b 2#usize (by scalar_tac)) fun b2 h2 ↦ ?_
  refine WP.spec_bind (Slice.index_usize_spec b 3#usize (by scalar_tac)) fun b3 h3 ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (Slice.index_usize_spec b 4#usize (by scalar_tac)) fun b4 h4 ↦ ?_
  refine WP.spec_bind (Slice.index_usize_spec b 5#usize (by scalar_tac)) fun b5 h5 ↦ ?_
  refine WP.spec_bind (Slice.index_usize_spec b 6#usize (by scalar_tac)) fun b6 h6 ↦ ?_
  refine WP.spec_bind (Slice.index_usize_spec b 7#usize (by scalar_tac)) fun b7 h7 ↦ ?_
  have e8 : (bytes b.val).take 8 = bytes [b0, b1, b2, b3] ++ bytes [b4, b5, b6, b7] := by
    rw [← bytes_append, bytes, bytes, ← List.map_take]
    congr 1
    refine List.ext_getElem (by simp; omega) fun i i1 i2 ↦ ?_
    have : i < 8 := by simpa using i2
    subst h0 h1 h2 h3 h4 h5 h6 h7
    rw [List.getElem_take]
    interval_cases i <;> rfl
  -- From the cache of a key both slots are read as they are.
  have read {k : vrf.Key} {first last : Std.U32} (hk : KeyHolds k seed first last)
      (h : bytes b.val = cacheBytes k.tree k.height.val) :
      core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) = first ∧
        core.num.U32.from_le_bytes (Array.make 4#usize [b4, b5, b6, b7]) = last := by
    have e : (bytes b.val).take 8 = littleEndian 4 first.val ++ littleEndian 4 last.val := by
      rw [h, cacheBytes, cacheOf, hk.tree]
      exact List.take_left' (by simp [littleEndian])
    rw [e8] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp [littleEndian, bytes])
    exact ⟨read_le _ _ e1, read_le _ _ e2⟩
  generalize core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3]) = first at read ⊢
  generalize core.num.U32.from_le_bytes (Array.make 4#usize [b4, b5, b6, b7]) = last at read ⊢
  by_cases hr : first > last
  · rw [ite_eq_left hr, WP.spec_ok]
    refine ⟨by simp, fun k f l hk h _ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := read hk h
    have := hk.range
    scalar_tac
  rw [ite_eq_right hr]
  have hr : first.val ≤ last.val := by scalar_tac
  obtain ⟨z, hz, h16, hcnt⟩ := exists_ok (kept.spec ⟨seed, first, last⟩ hr)
  rw [hz, bind_ok]
  have hcdef : count ⟨seed, first, last⟩ z.val = last.val / 2 ^ z.val - first.val / 2 ^ z.val + 1 := rfl
  have hle := Nat.div_le_div_right (c := 2 ^ z.val) hr
  refine WP.spec_bind (shr32.spec last z (by omega)) fun i hi ↦ ?_
  refine WP.spec_bind (shr32.spec first z (by omega)) fun j hj ↦ ?_
  refine WP.spec_bind (U32.sub_spec (by omega)) fun d hd ↦ ?_
  have hcast := to_usize d (by scalar_tac)
  have h1' : (1#usize : Std.Usize).val = 1 := rfl
  refine WP.spec_bind (Usize.add_spec (by omega)) fun c hc ↦ ?_
  have hc : c.val = count ⟨seed, first, last⟩ z.val := by omega
  refine WP.spec_bind (Usize.sub_spec (by scalar_tac)) fun x hx ↦ ?_
  have hx : x.val = b.length - 8 := by scalar_tac
  refine WP.spec_bind (Usize.mul_spec (by rw [hV]; omega)) fun y hy ↦ ?_
  rw [hV] at hy
  -- The height of a key is a function of its slots.
  have height {k : vrf.Key} (hk : KeyHolds k seed first last) : k.height = z := by
    have := hk.holds.height
    rw [hk.tree, hz] at this
    simpa using this.symm
  by_cases hxy : x = y
  swap
  · rw [ite_eq_left (by simp only [bne_iff_ne]; exact hxy), WP.spec_ok]
    refine ⟨by simp, fun k f l hk h _ ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := read hk h
    have := hlen k.tree k.height.val
    rw [← h, hbl, height hk, hk.tree, ← hc] at this
    exact absurd (UScalar.eq_of_val_eq (by omega)) hxy
  rw [ite_eq_right (by simp [hxy])]
  have hxy : b.length = 8 + 40 * c.val := by rw [hxy] at hx; omega
  refine WP.spec_bind (read_loop.spec b c (by omega) hxy c.val _ 0#usize (by simp) (by simp)
    fun j hj ↦ by simp at hj) fun v ⟨hv, hval⟩ ↦ ?_
  obtain ⟨F, hF, hF1, hF2⟩ := some_tree ⟨seed, first, last⟩ hr z.val v (by rw [hv, hc])
  refine WP.spec_bind (from_nodes.spec ⟨seed, first, last⟩ hr z hz hF v (by rw [hv, hc]) hF1)
    fun k ⟨hk, ht, hh⟩ ↦ ?_
  refine WP.spec_bind (Key.root.spec hk) fun a ha ↦ ?_
  -- From the cache of a key all nodes are right, so this is that key.
  have made {k0 : vrf.Key} {f l : Std.U32} (hk0 : KeyHolds k0 seed f l)
      (h : bytes b.val = cacheBytes k0.tree k0.height.val) :
      f = first ∧ l = last ∧ F = nodeOf ⟨seed, first, last⟩ := by
    obtain ⟨rfl, rfl⟩ := read hk0 h
    refine ⟨rfl, rfl, hF2 fun j hj ↦ ?_⟩
    rw [hval j (by omega), h, height hk0, hk0.tree, cacheBytes, cacheOf, ← List.drop_drop,
      List.drop_left' (by simp [littleEndian])]
    have hn (i : ℕ) : (nodeOf ⟨seed, first, last⟩ z.val i).length = 40 := by
      cases z.val <;> rw [nodeOf, treeNode] <;> split <;> exact shake40_length _
    exact chunk _ hn _ j (by omega) _
  refine WP.spec_bind (same.spec a root) fun r hrr ↦ ?_
  rw [ha] at hrr
  by_cases hrt : r = true
  swap
  · rw [ite_eq_right hrt, WP.spec_ok]
    refine ⟨by simp, fun k0 f l hk0 h hroot ↦ ?_⟩
    obtain ⟨rfl, rfl, rfl⟩ := made hk0 h
    exact absurd (hrr.2 hroot.symm) hrt
  rw [ite_eq_left hrt]
  have hroot := hrr.1 hrt
  have hf : k.tree.first = first := by rw [ht]
  have hl : k.tree.last = last := by rw [ht]
  have holds (h : F = nodeOf ⟨seed, first, last⟩) {k1 : vrf.Key} (h1 : KeyIs k1 F)
      (h2 : k1.tree = k.tree) : KeyHolds k1 seed first last :=
    ⟨h2.trans ht, by rw [h2, ht, ← h]; exact h1⟩
  -- In that case the proofs of the first and the last slot are the specification's, and verify.
  have valid (slot : Std.U32) (h1 : first.val ≤ slot.val) (h2 : slot.val ≤ last.val) {k1 k2 : vrf.Key}
      {q : Array Std.U8 1320#usize} (hk1 : KeyIs k1 F) (ht1 : k1.tree = k.tree)
      (hq : k1.proof slot = ok (q, k2)) (h : F = nodeOf ⟨seed, first, last⟩)
      (hpk : bytes root.val = publicKeyBytes (bytes seed.val) first.val last.val) :
      verifyBytes (bytes root.val) (word (UScalar.cast .U64 slot)) (bytes q.val) = true := by
    have := Key.proof_spec (holds h hk1 ht1) slot h1 h2
    rw [hq, WP.spec_ok] at this
    have hw : (word (UScalar.cast .U64 slot)).toNat = slot.val := cast64 slot
    rw [this.2, hpk, ← hw]
    have this32 : last.val < 2 ^ 32 := by clear * -; scalar_tac
    exact verify_prove_correct _ _ _ _ (by rwa [hw]) (by rwa [hw]) this32
  obtain ⟨⟨p, k1⟩, hp, hk1, ht1, hpp⟩ := exists_ok (Key.proof.spec hk first (by rw [hf]) (by rwa [hl]))
  simp only at hk1 ht1 hpp
  obtain ⟨⟨q, k2⟩, hq, hk2, ht2, hqq⟩ := exists_ok (Key.proof.spec hk1 last (by rwa [ht1, hf])
    (by rw [ht1, hl]))
  simp only at hk2 ht2 hqq
  refine WP.spec_bind (Pₘ := (· = (p, k1))) (by rw [hp, WP.spec_ok]) ?_
  rintro _ rfl
  refine WP.spec_bind (Pₘ := (· = (q, k2))) (by rw [hq, WP.spec_ok]) ?_
  rintro _ rfl
  refine WP.spec_bind (verify.spec _ _ _) fun r1 hr1 ↦ ?_
  rw [to_slice_val, to_slice_val] at hr1
  by_cases hv1 : r1 = true
  swap
  · rw [ite_eq_right hv1, WP.spec_ok]
    refine ⟨nofun, fun k0 f l hk0 h hpk ↦ ?_⟩
    obtain ⟨rfl, rfl, hF⟩ := made hk0 h
    exact absurd (hr1.trans (valid _ le_rfl hr hk rfl hp hF hpk)) hv1
  rw [ite_eq_left hv1]
  refine WP.spec_bind (verify.spec _ _ _) fun r2 hr2 ↦ ?_
  rw [to_slice_val, to_slice_val] at hr2
  by_cases hv2 : r2 = true
  swap
  · rw [ite_eq_right hv2, WP.spec_ok]
    refine ⟨nofun, fun k0 f l hk0 h hpk ↦ ?_⟩
    obtain ⟨rfl, rfl, hF⟩ := made hk0 h
    exact absurd (hr2.trans (valid _ hr le_rfl hk1 ht1 hq hF hpk)) hv2
  rw [ite_eq_left hv2, WP.spec_ok]
  refine ⟨fun k' hk' ↦ ?_, fun k0 f l hk0 h hpk ↦ ?_⟩
  · obtain rfl : k2 = k' := by simpa using hk'
    refine ⟨by rw [ht2, ht1, ht], F, hk2, hroot, ?_⟩
    have hsame {a b : vrf.Key} (ha : KeyIs a F) (hb : KeyIs b F) (h : a.tree = b.tree) (slot : ℕ) :
        proofOf a F slot = proofOf b F slot := by
      have hh : a.height = b.height := by
        have := ha.height
        rw [h, hb.height] at this
        simpa using this.symm
      have : siblingOf a F slot = siblingOf b F slot := by funext z; rw [siblingOf, siblingOf, h, hh]
      rw [proofOf, proofOf, h, this]
    rintro slot (rfl | rfl)
    · rw [hsame hk2 hk (ht2.trans ht1), ht2, ht1, hf, proofOf, ← hpp, ← hr1, hv1]
    · rw [hsame hk2 hk1 ht2, ht2, ht1, hl, proofOf, ← hqq, ← hr2, hv2]
  · obtain ⟨rfl, rfl, hF⟩ := made hk0 h
    exact ⟨k2, rfl, holds hF hk2 (ht2.trans ht1)⟩

end libxmss.Proofs.Vrf
