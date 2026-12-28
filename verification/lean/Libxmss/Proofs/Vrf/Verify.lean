import Libxmss.Proofs.Vrf.Climb

/-! # leanVRF: verification -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.Vrf

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- `claim` is this root, slot and proof, in words. -/
def ClaimIs (claim : vrf_lanes.Claim) (root : Bytes) (slot : UInt64) (proof : Bytes) : Prop :=
  Holds claim.root root ∧ word claim.slot = slot ∧ proof.length = 1320 ∧
    ∀ i < 33, Holds claim.values.val[i]! ((proof.drop (40 * i)).take 40)

/-- `value_at` copies 40 bytes. -/
theorem value_at.spec (x : Slice Std.U8) (i : Std.Usize) (h : i.val + 40 ≤ x.length) :
    vrf_lanes.value_at x i ⦃ r => bytes r.val = ((bytes x.val).drop i.val).take 40 ⦄ := by
  unfold vrf_lanes.value_at
  rw [vrf_lanes.VALUE_LEN]
  step as ⟨s, back, hs, hback⟩
  step as ⟨e, he⟩
  step as ⟨y, hy, hyl⟩
  step as ⟨z, hz⟩
  rw [hz, hback, Array.from_slice_val _ _ (by simpa [Slice.length, he] using hyl), hy, List.slice,
    he, Nat.add_sub_cancel_left]
  simp [bytes, List.map_take, List.map_drop]

theorem Claim.new_loop.spec (n : ℕ) (proof : Slice Std.U8) (h : proof.length = 1320)
    (v : Array (Array Std.U64 5#usize) 33#usize) (i : Std.Usize) (hn : i.val + n = 33)
    (hv : ∀ j < i.val, Holds v.val[j]! (value (bytes proof.val) j)) :
    vrf_lanes.Claim.new_loop proof v i ⦃ r =>
      ∀ j < 33, Holds r.val[j]! (value (bytes proof.val) j) ⦄ := by
  induction n generalizing v i with
  | zero =>
    rw [vrf_lanes.Claim.new_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    rwa [show i.val = 33 by omega] at hv
  | succ n ih =>
    have hN : vrf_lanes.VALUE_LEN.val = 40 := by simp [vrf_lanes.VALUE_LEN]
    rw [vrf_lanes.Claim.new_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (Usize.mul_spec (by rw [hN]; scalar_tac)) fun i1 hi1 ↦ ?_
    rw [hN] at hi1
    refine WP.spec_bind (value_at.spec proof i1 (by omega)) fun a ha ↦ ?_
    refine WP.spec_bind (words_of.spec a) fun a1 ha1 ↦ ?_
    refine WP.spec_bind (update.spec v i a1 (by simp; omega)) fun a2 ha2 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i2 hi2 ↦ ?_
    have hi2 : i2.val = i.val + 1 := by simpa using hi2
    rw [ha, hi1] at ha1
    exact ih a2 i2 (by omega)
      (fill (f := fun j a ↦ Holds a (value (bytes proof.val) j)) ha2 hi2 ha1 hv)

/-- `Claim::new` refuses wrong lengths only. -/
theorem Claim.new.spec (root : Slice Std.U8) (slot : Std.U64) (proof : Slice Std.U8) :
    vrf_lanes.Claim.new root slot proof ⦃ r => match r with
      | none => root.length ≠ 40 ∨ proof.length ≠ 1320
      | some c => ClaimIs c (bytes root.val) (word slot) (bytes proof.val) ⦄ := by
  have hN : vrf_lanes.VALUE_LEN = 40#usize := by unfold vrf_lanes.VALUE_LEN; rfl
  have hP : vrf_lanes.PROOF_LEN = ok 1320#usize := by
    rw [vrf_lanes.PROOF_LEN, hN]; exact SignVerify.usize_mul (by simp)
  rw [vrf_lanes.Claim.new]
  simp only [hN, hP, bind_ok, bne_iff_ne]
  by_cases h1 : root.len = 40#usize
  · rw [ite_eq_right (not_not.2 h1)]
    have h1 : root.length = 40 := by scalar_tac
    by_cases h2 : proof.len = 1320#usize
    · rw [ite_eq_right (not_not.2 h2)]
      have h2 : proof.length = 1320 := by scalar_tac
      refine WP.spec_bind (Claim.new_loop.spec 33 proof h2 _ 0#usize (by simp)
        fun j hj ↦ by simp at hj) fun v hv ↦ ?_
      refine WP.spec_bind (value_at.spec root 0#usize (by rw [h1]; simp)) fun a ha ↦ ?_
      refine WP.spec_bind (words_of.spec a) fun w hw ↦ ?_
      rw [ha, show (0#usize).val = 0 from rfl, List.drop_zero,
        List.take_of_length_le (by rw [bytes_length]; exact h1.le)] at hw
      rw [WP.spec_ok]
      exact ⟨hw, rfl, by rw [bytes_length]; exact h2, hv⟩
    · rw [ite_eq_left h2, WP.spec_ok]
      exact Or.inr (by scalar_tac)
  · rw [ite_eq_left h1, WP.spec_ok]
    exact Or.inl (by scalar_tac)

/-- A wrong length is never valid. -/
theorem verifyBytes_length (root proof : Bytes) (slot : UInt64)
    (h : root.length ≠ 40 ∨ proof.length ≠ 1320) : LeanVrf.verifyBytes root slot proof = false := by
  rw [LeanVrf.verifyBytes]
  split
  · split
    · rename_i h1 h2
      have h1 : root.length = 40 := h1
      have h2 : proof.length = 1320 := h2
      omega
    · rfl
  · rfl

/-- The specification's verdict for the right lengths, with the climb as a fold over the levels. -/
theorem verifyBytes_eq (root proof : Bytes) (slot : UInt64) (h1 : root.length = 40)
    (h2 : proof.length = 1320) : LeanVrf.verifyBytes root slot proof =
      ((List.range' 0 32).foldl (climbStep slot.toNat proof)
        (LeanVrf.leaf (value proof 0) slot.toNat) == root) := by
  have h1 : root.toArray.size = LeanVrf.valueBytes := h1
  have h2 : proof.toArray.size = LeanVrf.proofBytes := h2
  rw [LeanVrf.verifyBytes, dite_eq_left h1, dite_eq_left h2,
    LeanVrf.verify, LeanVrf.climb, LeanVrf.Proof.path, Wots.zipIdx_map_range, List.foldl_map,
    ← List.range_eq_range']
  rfl

include K in
omit [Inhabited S] in
/-- The secrets and the slots of the claims, in their lanes. -/
theorem verify_loop0.spec (n : ℕ) (claims : Slice vrf_lanes.Claim) (h : 0 < claims.length)
    (s : Array (Array Std.U64 5#usize) 8#usize) (slots : Array Std.U64 8#usize) (k : Std.Usize)
    (hn : k.val + n = K.width)
    (hs : ∀ l < k.val, l < claims.length → s.val[l]! = (claims.val[l]!).values.val[0]!)
    (ht : ∀ l < k.val, l < claims.length → slots.val[l]! = (claims.val[l]!).slot) :
    vrf_lanes.verify_loop0 L claims s slots k ⦃ r => ∀ l < K.width, l < claims.length →
      r.1.val[l]! = (claims.val[l]!).values.val[0]! ∧
        r.2.val[l]! = (claims.val[l]!).slot ⦄ := by
  have h8 := K.width_le
  induction n generalizing s slots k with
  | zero =>
    rw [vrf_lanes.verify_loop0]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    rw [show k.val = K.width by omega] at hs ht
    exact fun l hl hc ↦ ⟨hs l hl hc, ht l hl hc⟩
  | succ n ih =>
    rw [vrf_lanes.verify_loop0]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (claim_of.spec claims k h) fun c hc ↦ ?_
    refine WP.spec_bind (index.spec c.values 0#usize (by simp)) fun a ha ↦ ?_
    refine WP.spec_bind (update.spec s k a (by simp; omega)) fun s1 hs1 ↦ ?_
    refine WP.spec_bind (update.spec slots k c.slot (by simp; omega)) fun t1 ht1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    exact ih s1 t1 k1 (by omega)
      (fill (f := fun l a ↦ l < claims.length → a = (claims.val[l]!).values.val[0]!) hs1 hk1
        (fun hl ↦ by rw [ha, hc hl]; rfl) hs)
      (fill (f := fun l a ↦ l < claims.length → a = (claims.val[l]!).slot) ht1 hk1
        (fun hl ↦ by rw [hc hl]) ht)

theorem word_inj {x y : Std.U64} : word x = word y ↔ x = y := by
  rw [UScalar.eq_equiv_bv_eq]
  exact ⟨congrArg UInt64.toBitVec, congrArg UInt64.ofBitVec⟩

/-- Two values are equal exactly if their five words are. -/
theorem Holds.eq_iff {x y : Array Std.U64 5#usize} {g h : Bytes} (hx : Holds x g) (hy : Holds y h) :
    (∀ i < 5, x.val[i]! = y.val[i]!) ↔ g = h := by
  constructor
  · intro e
    rw [← (flatMap_words (fun i ↦ word x.val[i]!) 5 g).2 hx,
      ← (flatMap_words (fun i ↦ word x.val[i]!) 5 h).2 ⟨hy.1, fun i hi ↦
        (congrArg word (e i hi)).trans (hy.2 i hi)⟩]
  · rintro rfl i hi
    rw [← word_inj, hx.2 i hi, hy.2 i hi]

include K in
/-- The verdicts: whether each lane holds its claim's root. -/
theorem verify_loop2.spec (n : ℕ) (claims : Slice vrf_lanes.Claim) (h : claims.length ≤ K.width)
    (v : Array S 5#usize) (out : Array Bool 8#usize) (k : Std.Usize)
    (hn : k.val + n = claims.length)
    (ho : ∀ l < k.val, ∀ x root : Bytes, LaneHolds K v l x → Holds (claims.val[l]!).root root →
      out.val[l]! = (x == root)) :
    vrf_lanes.verify_loop2 L claims v out k ⦃ r => ∀ l < claims.length, ∀ x root : Bytes,
      LaneHolds K v l x → Holds (claims.val[l]!).root root → r.val[l]! = (x == root) ⦄ := by
  have h8 := K.width_le
  induction n generalizing out k with
  | zero =>
    rw [vrf_lanes.verify_loop2, ite_eq_right (by scalar_tac), WP.spec_ok]
    rwa [show k.val = claims.length by omega] at ho
  | succ n ih =>
    rw [vrf_lanes.verify_loop2, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (lane.spec K v k (by omega)) fun x hx ↦ ?_
    refine WP.spec_bind (slice_index.spec claims k (by omega)) fun c hc ↦ ?_
    have get (a : Array Std.U64 5#usize) (i : Std.Usize) (hi : i.val < 5) :
        Array.index_usize a i = ok a.val[i.val]! := by
      obtain ⟨y, hy, rfl⟩ := exists_ok (index.spec a i (by simpa using hi))
      exact hy
    simp only [get _ 0#usize (by simp), get _ 1#usize (by simp), get _ 2#usize (by simp),
      get _ 3#usize (by simp), get _ 4#usize (by simp), bind_ok]
    refine WP.spec_bind (Pₘ := fun b : Bool ↦ b = true ↔ ∀ i < 5, x.val[i]! = c.root.val[i]!)
      ?_ fun b hb ↦ ?_
    · have e : (∀ i < 5, x.val[i]! = c.root.val[i]!) ↔ x.val[0]! = c.root.val[0]! ∧
          x.val[1]! = c.root.val[1]! ∧ x.val[2]! = c.root.val[2]! ∧
          x.val[3]! = c.root.val[3]! ∧ x.val[4]! = c.root.val[4]! :=
        ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
          h 4 (by decide)⟩, fun ⟨h0, h1, h2, h3, h4⟩ i hi ↦ by interval_cases i <;> assumption⟩
      rw [e]
      split_ifs <;> rw [WP.spec_ok] <;> simp_all
    refine WP.spec_bind (update.spec out k b (by simp; omega)) fun out1 ho1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    exact ih out1 k1 (by omega) (fill (f := fun l a ↦ ∀ x root : Bytes, LaneHolds K v l x →
      Holds (claims.val[l]!).root root → a = (x == root)) ho1 hk1
      (fun y root hy hr ↦ by
        rw [Bool.eq_iff_iff, hb, beq_iff_eq]
        exact (hx y hy).eq_iff (hc ▸ hr)) ho)

/-- `verify` says of each claim what the specification says. -/
theorem verify.lanes (claims : Slice vrf_lanes.Claim) (h0 : 0 < claims.length)
    (h : claims.length ≤ K.width) :
    vrf_lanes.verify L claims ⦃ r => ∀ (i : ℕ) (hi : i < claims.length) (root proof : Bytes) (slot : UInt64),
      ClaimIs claims.val[i] root slot proof →
        r.val[i]! = LeanVrf.verifyBytes root slot proof ⦄ := by
  have h8 := K.width_le
  rw [vrf_lanes.verify]
  refine WP.spec_bind (verify_loop0.spec K K.width claims h0 _ _ 0#usize (by simp)
    (fun l hl ↦ by simp at hl) fun l hl ↦ by simp at hl) ?_
  rintro ⟨s, slots⟩ hs
  refine WP.spec_bind (load.spec K s) fun a ha ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (K.load _ 0#usize (by simp; omega)) fun t ht ↦ ?_
  refine WP.spec_bind (leaves.spec K a t) fun v hv ↦ ?_
  refine WP.spec_bind (verify_loop1.spec K 32 claims h0 v 0#usize (by simp)) fun v1 hv1 ↦ ?_
  refine WP.spec_mono (verify_loop2.spec K claims.length claims h v1 _ 0#usize (by simp)
    fun l hl ↦ by simp at hl) fun r hr i hi root proof slot hc ↦ ?_
  have hw : i < K.width := by omega
  rw [← getElem!_pos claims.val i hi] at hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨s1, s2⟩ := hs i hw hi
  dsimp only at s1 s2
  have ht := ht i hw
  rw [Array.val_to_slice, show (0#usize).val + i = i by simp, s2] at ht
  have hn : (claims.val[i]!).slot.val = slot.toNat := by rw [← c2]; rfl
  rw [verifyBytes_eq root proof slot c1.1 c3, ← hn]
  refine hr i hi _ _ (hv1 i hw hi proof _ c4 (hv i hw _ _ (by scalar_tac)
    (ha i hw _ (by rw [s1]; exact c4 0 (by decide))) ?_)) c1
  rw [ht, c2, hn, UInt64.ofNat_toNat]

end libxmss.Proofs.Vrf
