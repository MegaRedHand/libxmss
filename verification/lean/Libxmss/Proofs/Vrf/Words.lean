import Libxmss.Proofs.Vrf.Absorb

/-! # leanVRF: values in five words, leaves and nodes, in every lane -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Keccak libxmss.Proofs.Hash

namespace libxmss.Proofs.Vrf

/-- The words `w` hold the 40 bytes `h`. -/
def Holds (w : Array Std.U64 5#usize) (h : Bytes) : Prop :=
  h.length = 40 ∧ ∀ i < 5, word w.val[i]! = littleEndianLane h i

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- Lane `k` of the registers `v` holds the 40 bytes `h`. -/
def LaneHolds (v : Array S 5#usize) (k : ℕ) (h : Bytes) : Prop :=
  h.length = 40 ∧ ∀ i < 5, K.lane v.val[i]! k = littleEndianLane h i

/-- The words from `i` on are read from the bytes. -/
theorem words_of_loop.spec (x : Array Std.U8 40#usize) (n : ℕ) :
    ∀ (out : Array Std.U64 5#usize) (i : Std.Usize), i.val + n = 5 →
      (∀ j < i.val, word out.val[j]! = littleEndianLane (bytes x.val) j) →
      vrf_lanes.words_of_loop x out i
        ⦃ r => ∀ j < 5, word r.val[j]! = littleEndianLane (bytes x.val) j ⦄ := by
  induction n with
  | zero =>
    intro out i hi h
    rw [vrf_lanes.words_of_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact fun j hj ↦ h j (by omega)
  | succ n ih =>
    intro out i hi h
    rw [vrf_lanes.words_of_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (UScalar.mul_spec (by scalar_tac)) fun p hp ↦ ?_
    replace hp : p.val = 8 * i.val := hp
    have h40 : (40#usize).val = 40 := rfl
    refine WP.spec_bind (index.spec x p (by omega)) fun b0 h0 ↦ ?_
    iterate 7
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun q hq ↦ ?_
      refine WP.spec_bind (index.spec x q (by scalar_tac)) fun b hb ↦ ?_
      rw [hq, hp] at hb
      clear hq q
    simp only [lift, bind_ok]
    refine WP.spec_bind (update.spec out i _ (by simp; omega)) fun out' ho ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
    replace hi' : i'.val = i.val + 1 := hi'
    refine ih out' i' (by omega) fun j hj ↦ ?_
    rw [ho]
    by_cases hji : j = i.val
    · rw [ite_eq_left hji, u64_from_le_bytes, hji]
      refine lane_congr fun t ht ↦ ?_
      rw [← bytes_getD x.val (by simp; omega)]
      rw [hp] at h0
      subst_vars
      interval_cases t <;> rfl
    · rw [ite_eq_right hji]
      exact h j (by omega)

theorem words_of.spec (x : Array Std.U8 40#usize) :
    vrf_lanes.words_of x ⦃ r => Holds r (bytes x.val) ⦄ := by
  refine WP.spec_mono (words_of_loop.spec x 5 _ 0#usize rfl fun j hj ↦ by simp at hj) fun r hr ↦ ?_
  exact ⟨by simp, hr⟩

/-- The bytes from word `i` on are written. -/
theorem value_of_loop.spec (x : Array Std.U64 5#usize) (n : ℕ) :
    ∀ (out : Array Std.U8 40#usize) (i : Std.Usize), i.val + n = 5 →
      (∀ j < i.val, littleEndianLane (bytes out.val) j = word x.val[j]!) →
      vrf_lanes.value_of_loop x out i
        ⦃ r => ∀ j < 5, littleEndianLane (bytes r.val) j = word x.val[j]! ⦄ := by
  induction n with
  | zero =>
    intro out i hi h
    rw [vrf_lanes.value_of_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact fun j hj ↦ h j (by omega)
  | succ n ih =>
    intro out i hi h
    rw [vrf_lanes.value_of_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (UScalar.mul_spec (by scalar_tac)) fun p hp ↦ ?_
    replace hp : p.val = 8 * i.val := hp
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun q hq ↦ ?_
    replace hq : q.val = p.val + 8 := hq
    have h40 : (40#usize).val = 40 := rfl
    refine WP.spec_bind (Array.index_mut_SliceIndexRangeUsizeSlice.step _ _ (by scalar_tac)
      (by scalar_tac)) ?_
    rintro ⟨s, back⟩ ⟨-, hs, hb⟩
    refine WP.spec_bind (index.spec x i (by simp; omega)) fun w hw ↦ ?_
    simp only [lift, bind_ok]
    refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _
      (by rw [hs, Array.length_to_slice]; simp [hq])) fun s2 hs2 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
    replace hi' : i'.val = i.val + 1 := hi'
    refine ih _ i' (by omega) fun j hj ↦ ?_
    have e : bytes (back s2).val =
        (bytes out.val).take (8 * i.val) ++ (wordBytes (word w) ++ (bytes out.val).drop (8 * i.val + 8)) := by
      have hl : (core.num.U64.to_le_bytes w).val.length = 8 := by simp
      rw [hb, hs2, to_slice_val, List.setSlice!, ← u64_to_le_bytes]
      simp only [hl, hp, Array.length_eq, h40, show min 8 (40 - 8 * i.val) = 8 by omega,
        List.take_of_length_le hl.le, bytes, List.map_append, List.map_take, List.map_drop,
        List.append_assoc]
    have ht : ((bytes out.val).take (8 * i.val)).length = 8 * i.val := by simp; omega
    rw [e]
    by_cases hji : j = i.val
    · have := lane_append_right (b := wordBytes (word w) ++ (bytes out.val).drop (8 * i.val + 8)) ht 0
      rw [hji, ← hw]
      refine this.trans ?_
      rw [lane_append_left (n := 1) (by simp [wordBytes]) (by decide), lane_of_wordBytes]
    · rw [lane_append_left ht (by omega), ← h j (by omega)]
      conv_rhs => rw [← List.take_append_drop (8 * i.val) (bytes out.val)]
      rw [lane_append_left ht (by omega)]

theorem value_of.spec (x : Array Std.U64 5#usize) :
    vrf_lanes.value_of x ⦃ r => ∀ h, Holds x h → bytes r.val = h ⦄ := by
  refine WP.spec_mono (value_of_loop.spec x 5 _ 0#usize rfl fun j hj ↦ by simp at hj) fun r hr h hh ↦ ?_
  exact ext_lanes 5 (by simp) hh.1 fun j hj ↦ (hr j hj).trans (hh.2 j hj)

theorem lane.spec (v : Array S 5#usize) (k : Std.Usize) (hk : k.val < K.width) :
    vrf_lanes.lane L v k ⦃ r => ∀ h, LaneHolds K v k.val h → Holds r h ⦄ := by
  unfold vrf_lanes.lane
  simp (disch := simp) only [index_eq, bind_ok]
  refine WP.spec_bind (K.get _ k hk) fun x0 h0 ↦ ?_
  refine WP.spec_bind (K.get _ k hk) fun x1 h1 ↦ ?_
  refine WP.spec_bind (K.get _ k hk) fun x2 h2 ↦ ?_
  refine WP.spec_bind (K.get _ k hk) fun x3 h3 ↦ ?_
  refine WP.spec_bind (K.get _ k hk) fun x4 h4 ↦ ?_
  rw [WP.spec_ok]
  refine fun h hh ↦ ⟨hh.1, fun i hi ↦ ?_⟩
  rw [← hh.2 i hi]
  interval_cases i
  exacts [h0, h1, h2, h3, h4]

omit [Inhabited S] in
/-- The inner loop of `load` collects word `i` of every lane. -/
theorem load_word.spec (x : Array (Array Std.U64 5#usize) 8#usize) (i : Std.Usize) (hi : i.val < 5)
    (n : ℕ) : ∀ (w : Array Std.U64 8#usize) (k : Std.Usize), k.val + n = K.width →
      (∀ j < k.val, w.val[j]! = x.val[j]!.val[i.val]!) →
      vrf_lanes.load_loop0_loop0 L x i w k
        ⦃ r => ∀ j < K.width, r.val[j]! = x.val[j]!.val[i.val]! ⦄ := by
  have h8 := K.width_le
  induction n with
  | zero =>
    intro w k hk h
    rw [vrf_lanes.load_loop0_loop0]
    refine WP.spec_bind K.WIDTH fun m hm ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    exact fun j hj ↦ h j (by omega)
  | succ n ih =>
    intro w k hk h
    rw [vrf_lanes.load_loop0_loop0]
    refine WP.spec_bind K.WIDTH fun m hm ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (index.spec x k (by simp; omega)) fun a ha ↦ ?_
    refine WP.spec_bind (index.spec a i (by simpa using hi)) fun b hb ↦ ?_
    refine WP.spec_bind (update.spec w k b (by simp; omega)) fun w' hw ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k' hk' ↦ ?_
    replace hk' : k'.val = k.val + 1 := hk'
    refine ih w' k' (by omega) fun j hj ↦ ?_
    rw [hw]
    by_cases hjk : j = k.val
    · rw [ite_eq_left hjk, hb, ha, hjk]
    · rw [ite_eq_right hjk]
      exact h j (by omega)

/-- The outer loop of `load` puts word `i` of every lane in register `i`. -/
theorem load_loop.spec (x : Array (Array Std.U64 5#usize) 8#usize) (n : ℕ) :
    ∀ (out : Array S 5#usize) (i : Std.Usize), i.val + n = 5 →
      (∀ j < i.val, ∀ k < K.width, K.lane out.val[j]! k = word x.val[k]!.val[j]!) →
      vrf_lanes.load_loop0 L x out i
        ⦃ r => ∀ j < 5, ∀ k < K.width, K.lane r.val[j]! k = word x.val[k]!.val[j]! ⦄ := by
  induction n with
  | zero =>
    intro out i hi h
    rw [vrf_lanes.load_loop0, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact fun j hj ↦ h j (by omega)
  | succ n ih =>
    intro out i hi h
    rw [vrf_lanes.load_loop0, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (load_word.spec K x i (by omega) K.width _ 0#usize (by simp)
      fun j hj ↦ by simp at hj) fun w hw ↦ ?_
    simp only [lift, bind_ok]
    refine WP.spec_bind (K.load _ 0#usize (by simpa using K.width_le)) fun t ht ↦ ?_
    refine WP.spec_bind (update.spec out i t (by simp; omega)) fun out' ho ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
    replace hi' : i'.val = i.val + 1 := hi'
    refine ih out' i' (by omega) fun j hj k hk ↦ ?_
    rw [ho]
    by_cases hji : j = i.val
    · rw [ite_eq_left hji, ht k hk, to_slice_val, hji, ← hw k hk]
      simp
    · rw [ite_eq_right hji]
      exact h j (by omega) k hk

theorem load.spec (x : Array (Array Std.U64 5#usize) 8#usize) :
    vrf_lanes.load L x ⦃ r => ∀ k < K.width, ∀ h, Holds x.val[k]! h → LaneHolds K r k h ⦄ := by
  unfold vrf_lanes.load
  refine WP.spec_bind (K.splat _) fun z _ ↦ ?_
  refine WP.spec_mono (load_loop.spec K x 5 _ 0#usize rfl fun j hj ↦ by simp at hj) fun r hr ↦ ?_
  exact fun k hk h hh ↦ ⟨hh.1, fun i hi ↦ (hr i hi k hk).trans (hh.2 i hi)⟩

include K in
/-- Each turn adds one lane; what was there stays. -/
theorem append_loop.spec (v : Array S 5#usize) (count : Std.Usize) (x : ℕ → Bytes)
    (hx : ∀ k < K.width, k < count.val → LaneHolds K v k (x k)) (l : ℕ) (hl : l + 8 < 2 ^ 32)
    (n : ℕ) :
    ∀ (out : alloc.vec.Vec (Array Std.U8 40#usize)) (k : Std.Usize),
      k.val + n = min K.width count.val → out.val.length = l + k.val →
      vrf_lanes.append_loop L out v count k ⦃ r => r.val.length = l + min K.width count.val ∧
        (∀ i < l + k.val, r.val[i]! = out.val[i]!) ∧
        ∀ j, k.val ≤ j → j < min K.width count.val → bytes r.val[l + j]!.val = x j ⦄ := by
  have h8 := K.width_le
  induction n with
  | zero =>
    intro out k hk ho
    rw [vrf_lanes.append_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    have e : ∀ a b : Result (alloc.vec.Vec (Array Std.U8 40#usize)),
        (if k < w then if k < count then a else b else b) = b := fun a b ↦ by
      by_cases h1 : k < w
      · rw [ite_eq_left h1, ite_eq_right (by scalar_tac)]
      · rw [ite_eq_right h1]
    rw [e, WP.spec_ok]
    exact ⟨by omega, fun _ _ ↦ rfl, fun j h1 h2 ↦ by omega⟩
  | succ n ih =>
    intro out k hk ho
    rw [vrf_lanes.append_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac), ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (lane.spec K v k (by omega)) fun a ha ↦ ?_
    refine WP.spec_bind (value_of.spec a) fun b hb ↦ ?_
    refine WP.spec_bind (alloc.vec.Vec.push_spec out b (by scalar_tac)) fun out' ho' ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k' hk' ↦ ?_
    replace hk' : k'.val = k.val + 1 := hk'
    refine WP.spec_mono (ih out' k' (by omega) (by simp [ho', ho, hk']; omega)) fun r hr ↦ ?_
    obtain ⟨h1, h2, h3⟩ := hr
    refine ⟨h1, fun i hi ↦ ?_, fun j hj hm ↦ ?_⟩
    · rw [h2 i (by omega), ho', getElem!_pos _ i (by simp; omega), getElem!_pos _ i (by omega),
        List.getElem_append_left]
    · by_cases hjk : j = k.val
      · have := hb _ (ha _ (hx k.val (by omega) (by omega)))
        rw [hjk, h2 _ (by omega), ho', ← ho, ← this]
        simp
      · exact h3 j (by omega) hm

/-- `append` adds the first `count` lanes, or all. A vector of `2^32 - 8` values has no room for eight more
if a `usize` has 32 bits, so the bound is strict. -/
theorem append.spec (out : alloc.vec.Vec (Array Std.U8 40#usize)) (v : Array S 5#usize)
    (count : Std.Usize) (h : out.val.length + 8 < 2 ^ 32) (x : ℕ → Bytes)
    (hx : ∀ k < K.width, k < count.val → LaneHolds K v k (x k)) :
    vrf_lanes.append L out v count ⦃ r => r.val.length = out.val.length + min K.width count.val ∧
      (∀ i < out.val.length, r.val[i]! = out.val[i]!) ∧
      ∀ k < min K.width count.val, bytes r.val[out.val.length + k]!.val = x k ⦄ := by
  refine WP.spec_mono (append_loop.spec K v count x hx _ h _ out 0#usize (Nat.zero_add _) rfl)
    fun r hr ↦ ⟨hr.1, hr.2.1, fun k hk ↦ hr.2.2 k (Nat.zero_le _) hk⟩

omit [Inhabited S] in
/-- The numbers from `first` on, one for each lane. -/
theorem consecutive_loop.spec (first : Std.U64) (h : first.val + 8 ≤ 2 ^ 64) (n : ℕ) :
    ∀ (x : Array Std.U64 8#usize) (k : Std.Usize), k.val + n = K.width →
      (∀ j < k.val, x.val[j]!.val = first.val + j) →
      vrf_lanes.consecutive_loop L first x k ⦃ r => ∀ j < K.width, r.val[j]!.val = first.val + j ⦄ := by
  have h8 := K.width_le
  induction n with
  | zero =>
    intro x k hk hx
    rw [vrf_lanes.consecutive_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    exact fun j hj ↦ hx j (by omega)
  | succ n ih =>
    intro x k hk hx
    rw [vrf_lanes.consecutive_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    simp only [lift, bind_ok]
    have hc : (UScalar.cast .U64 k).val = k.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq .U64 k (by simp; omega)
    refine WP.spec_bind (UScalar.add_spec (by rw [hc]; scalar_tac)) fun i hi ↦ ?_
    refine WP.spec_bind (update.spec x k i (by simp; omega)) fun x' hx' ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k' hk' ↦ ?_
    replace hk' : k'.val = k.val + 1 := hk'
    refine ih x' k' (by omega) fun j hj ↦ ?_
    rw [hx']
    by_cases hjk : j = k.val
    · rw [ite_eq_left hjk, hi, hc, hjk]
    · rw [ite_eq_right hjk]
      exact hx j (by omega)

omit [Inhabited S] in
theorem consecutive.spec (first : Std.U64) (h : first.val + 8 ≤ 2 ^ 64) :
    vrf_lanes.consecutive L first ⦃ r => ∀ k < K.width,
      K.lane r k = UInt64.ofNat (first.val + k) ⦄ := by
  unfold vrf_lanes.consecutive
  refine WP.spec_bind (consecutive_loop.spec K first h K.width _ 0#usize (by simp)
    fun j hj ↦ by simp at hj) fun x hx ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_mono (K.load _ 0#usize (by simpa using K.width_le)) fun r hr k hk ↦ ?_
  rw [hr k hk, to_slice_val, ← hx k hk, word_eq_ofNat]
  simp

/-- The last word of the padding. -/
theorem LAST_eq : vrf_lanes.LAST = ok 0x8000000000000000#u64 := by
  rw [vrf_lanes.LAST]; rfl

theorem leaves.spec (secret : Array S 5#usize) (slots : S) :
    vrf_lanes.leaves L secret slots ⦃ r => ∀ k < K.width, ∀ (x : Bytes) (s : ℕ), s < 2 ^ 64 →
      LaneHolds K secret k x → K.lane slots k = UInt64.ofNat s →
      LaneHolds K r k (LeanVrf.leaf x s) ⦄ := by
  unfold vrf_lanes.leaves
  refine WP.spec_bind (K.splat _) fun z hz ↦ ?_
  simp (disch := simp) only [lift, bind_ok, index_eq, update_eq, LAST_eq]
  refine WP.spec_bind (K.splat _) fun t0 h0 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t1 h1 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t2 h2 ↦ ?_
  refine WP.spec_mono (permute_first.spec K _) fun r hr k hk x s _ hx hs ↦ ?_
  have hd : (LeanVrf.leafDomain ++ (x ++ LeanVrf.littleEndian 8 s)).length = 8 * 7 := by
    simp only [List.length_append, hx.1, littleEndian_length]; rfl
  refine ⟨shake40_length _, fun i hi ↦ (hr k hk i hi).trans ?_⟩
  rw [LeanVrf.leaf, List.append_assoc]
  refine shake40_lanes K _ k _ (by omega) ?_ i hi
  rw [blockWords_whole _ _ 7 hd (by decide)]
  have e0 : littleEndianLane (LeanVrf.leafDomain ++ (x ++ LeanVrf.littleEndian 8 s)) 0 =
      K.lane t0 k := by
    rw [h0 k hk, u64_from_le_bytes]
    exact lane_append_left (n := 1) rfl (by decide)
  have e1 : ∀ j < 5, littleEndianLane (LeanVrf.leafDomain ++ (x ++ LeanVrf.littleEndian 8 s)) (1 + j) =
      K.lane secret.val[j]! k := fun j hj ↦ by
    rw [lane_append_right (n := 1) rfl, lane_append_left (n := 5) hx.1 hj, hx.2 j hj]
  have e2 : littleEndianLane (LeanVrf.leafDomain ++ (x ++ LeanVrf.littleEndian 8 s)) (1 + (5 + 0)) =
      K.lane slots k := by
    rw [lane_append_right (n := 1) rfl, lane_append_right (n := 5) hx.1, littleEndian_lane, hs]
  have p1 : K.lane t1 k = 0x1f := by rw [h1 k hk, vrf_lanes.FIRST]; rfl
  have p2 : K.lane t2 k = 0x8000000000000000 := h2 k hk
  have p0 : K.lane z k = 0 := hz k hk
  have tail : (List.range (17 - 7)).map
      (littleEndianLane (0x1f :: (List.replicate (134 - 8 * 7) 0 ++ [0x80]))) =
        [0x1f, 0, 0, 0, 0, 0, 0, 0, 0, 0x8000000000000000] := by decide
  rw [tail]
  generalize LeanVrf.leafDomain ++ (x ++ LeanVrf.littleEndian 8 s) = d at *
  change _ = [littleEndianLane d 0, littleEndianLane d (1 + 0), littleEndianLane d (1 + 1),
    littleEndianLane d (1 + 2), littleEndianLane d (1 + 3), littleEndianLane d (1 + 4),
    littleEndianLane d (1 + (5 + 0))] ++ _
  rw [e0, e1 0 (by decide), e1 1 (by decide), e1 2 (by decide), e1 3 (by decide), e1 4 (by decide),
    e2, ← p1, ← p2, ← p0]
  simp only [Array.set_val_eq, Array.repeat_val, UScalar.ofNatCore_val_eq]
  rfl

theorem nodes.spec (left right : Array S 5#usize) :
    vrf_lanes.nodes L left right ⦃ r => ∀ k < K.width, ∀ x y : Bytes,
      LaneHolds K left k x → LaneHolds K right k y → LaneHolds K r k (LeanVrf.node x y) ⦄ := by
  unfold vrf_lanes.nodes
  refine WP.spec_bind (K.splat _) fun z hz ↦ ?_
  simp (disch := simp) only [bind_ok, index_eq, update_eq, LAST_eq]
  refine WP.spec_bind (K.splat _) fun t1 h1 ↦ ?_
  refine WP.spec_bind (K.splat _) fun t2 h2 ↦ ?_
  refine WP.spec_mono (permute_first.spec K _) fun r hr k hk x y hx hy ↦ ?_
  have hd : (x ++ y).length = 8 * 10 := by rw [List.length_append, hx.1, hy.1]
  refine ⟨shake40_length _, fun i hi ↦ (hr k hk i hi).trans ?_⟩
  rw [LeanVrf.node]
  refine shake40_lanes K _ k _ (by omega) ?_ i hi
  rw [blockWords_whole _ _ 10 hd (by decide)]
  have e1 : ∀ j < 5, littleEndianLane (x ++ y) j = K.lane left.val[j]! k := fun j hj ↦ by
    rw [lane_append_left (n := 5) hx.1 hj, hx.2 j hj]
  have e2 : ∀ j < 5, littleEndianLane (x ++ y) (5 + j) = K.lane right.val[j]! k := fun j hj ↦ by
    rw [lane_append_right (n := 5) hx.1, hy.2 j hj]
  have p1 : K.lane t1 k = 0x1f := by rw [h1 k hk, vrf_lanes.FIRST]; rfl
  have p2 : K.lane t2 k = 0x8000000000000000 := h2 k hk
  have p0 : K.lane z k = 0 := hz k hk
  have tail : (List.range (17 - 10)).map
      (littleEndianLane (0x1f :: (List.replicate (134 - 8 * 10) 0 ++ [0x80]))) =
        [0x1f, 0, 0, 0, 0, 0, 0x8000000000000000] := by decide
  rw [tail]
  generalize x ++ y = d at *
  change _ = [littleEndianLane d 0, littleEndianLane d 1, littleEndianLane d 2,
    littleEndianLane d 3, littleEndianLane d 4, littleEndianLane d (5 + 0),
    littleEndianLane d (5 + 1), littleEndianLane d (5 + 2), littleEndianLane d (5 + 3),
    littleEndianLane d (5 + 4)] ++ _
  rw [e1 0 (by decide), e1 1 (by decide), e1 2 (by decide), e1 3 (by decide), e1 4 (by decide),
    e2 0 (by decide), e2 1 (by decide), e2 2 (by decide), e2 3 (by decide), e2 4 (by decide),
    ← p1, ← p2, ← p0]
  simp only [Array.set_val_eq, Array.repeat_val, UScalar.ofNatCore_val_eq]
  rfl

end libxmss.Proofs.Vrf
