import Libxmss.Proofs.Lanes.Hash.Words

/-! # Hash values and address fields in words -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec libxmss.Proofs.Hash

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- The big-endian field `x`, as the words hold it. -/
def field (x : ℕ) : UInt64 := Keccak.littleEndianLane (Spec.be 4 x) 0

/-- The four bytes of a field. -/
theorem field_eq (x : ℕ) : ∃ b0 b1 b2 b3, Spec.be 4 x = [b0, b1, b2, b3] ∧
    field x = pack b0 b1 b2 b3 0 0 0 0 := ⟨_, _, _, _, rfl, rfl⟩

/-- The words of a value, byte by byte. -/
theorem value_bytes {x y z : UInt64} {h : Bytes} (hh : h = valueBytes x y z ∧ z.toNat < 2 ^ 32) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19,
      h = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
        b19] ∧
      x = pack b0 b1 b2 b3 b4 b5 b6 b7 ∧ y = pack b8 b9 b10 b11 b12 b13 b14 b15 ∧
      z = pack b16 b17 b18 b19 0 0 0 0 := by
  obtain ⟨rfl, hz⟩ := hh
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := exists_pack x
  obtain ⟨b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩ := exists_pack y
  obtain ⟨b16, b17, b18, b19, c0, c1, c2, c3, rfl⟩ := exists_pack z
  have h0 := (packF_lt ([b16, b17, b18, b19, c0, c1, c2, c3].getD · 0)).1 hz
  obtain rfl : c0 = 0 := h0 4 (by decide) (by decide)
  obtain rfl : c1 = 0 := h0 5 (by decide) (by decide)
  obtain rfl : c2 = 0 := h0 6 (by decide) (by decide)
  obtain rfl : c3 = 0 := h0 7 (by decide) (by decide)
  refine ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
    ?_, rfl, rfl, rfl⟩
  rw [valueBytes, pack_wordBytes, pack_wordBytes, pack_wordBytes]
  rfl

/-- Words given byte by byte are a value. -/
theorem value_pack (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 : UInt8) :
    [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19] =
        valueBytes (pack b0 b1 b2 b3 b4 b5 b6 b7) (pack b8 b9 b10 b11 b12 b13 b14 b15)
          (pack b16 b17 b18 b19 0 0 0 0) ∧ (pack b16 b17 b18 b19 0 0 0 0).toNat < 2 ^ 32 := by
  refine ⟨?_, (packF_lt ([b16, b17, b18, b19, 0, 0, 0, 0].getD · 0)).2 fun k h4 h8 ↦ ?_⟩
  · rw [valueBytes, pack_wordBytes, pack_wordBytes, pack_wordBytes]
    rfl
  · interval_cases k <;> rfl

/-- An array is made from its list. -/
theorem array_eq_make {α : Type} {n : Std.Usize} (a : Array α n) :
    ∃ l : List α, ∃ hl : l.length = n.val, a = Array.make n l hl :=
  ⟨a.val, by simp, by ext1; simp⟩

/-- Reading an entry within the array. -/
theorem index_eq {α : Type} [Inhabited α] {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (h : i.val < n.val) : a.index_usize i = ok a.val[i.val]! := by
  have hl : i.val < a.val.length := by simpa using h
  have e : a[i]? = some a.val[i.val]! := by
    rw [getElem!_pos a.val i.val hl]
    exact List.getElem?_eq_getElem hl
  rw [Array.index_usize, e]

/-- Writing an entry within the array. -/
theorem update_eq {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (b : α)
    (h : i.val < n.val) : a.update i b = ok (a.set i b) := by
  have hl : i.val < a.val.length := by simpa using h
  have e : a[i]? = some a.val[i.val] := List.getElem?_eq_getElem hl
  rw [Array.update, e]
  rfl

theorem to_slice_val {α : Type} {n : Std.Usize} (a : Array α n) : a.to_slice.val = a.val := by
  simp [Array.to_slice]

/-- An entry of a list with one entry replaced. -/
theorem getElem!_set {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (b : α) (hi : i < l.length) :
    (l.set i b)[j]! = if j = i then b else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : j = i
  · subst h; simp [hi]
  · simp [h, Ne.symm h]

/-- Three words, one by one. -/
theorem array3 {α : Type} (w : Array α 3#usize) :
    ∃ x y z, w = Array.make 3#usize [x, y, z] := by
  obtain ⟨l, hl, rfl⟩ := array_eq_make w
  match l, hl with
  | [x, y, z], _ => exact ⟨x, y, z, rfl⟩

theorem holds_make (a b c : Std.U64) (h) (x : Bytes) : Holds (Array.make 3#usize [a, b, c] h) x ↔
    x = valueBytes (word a) (word b) (word c) ∧ (word c).toNat < 2 ^ 32 := Iff.rfl

theorem Lawful.holds_make (a b c : S) (h) (k : ℕ) (x : Bytes) :
    K.Holds (Array.make 3#usize [a, b, c] h) k x ↔
      x = valueBytes (K.lane a k) (K.lane b k) (K.lane c k) ∧ (K.lane c k).toNat < 2 ^ 32 := Iff.rfl

/-- The words of 20 bytes. -/
private theorem words_make
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 : Std.U8)
    (h1 h2 h3 h4) :
    Holds (Array.make 3#usize
      [core.num.U64.from_le_bytes (Array.make 8#usize [x0, x1, x2, x3, x4, x5, x6, x7] h1),
        core.num.U64.from_le_bytes (Array.make 8#usize [x8, x9, x10, x11, x12, x13, x14, x15] h2),
        UScalar.cast .U64 (core.num.U32.from_le_bytes (Array.make 4#usize [x16, x17, x18, x19] h3))]
        h4)
      (bytes [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
        x18, x19]) := by
  rw [holds_make, u64_from_le_bytes, u64_from_le_bytes, u32_from_le_bytes]
  exact value_pack ..

/-- A list of 20 items, one by one. -/
private theorem list20 {α : Type} [Inhabited α] (l : List α) (h : l.length = 20) :
    l = [l[0]!, l[1]!, l[2]!, l[3]!, l[4]!, l[5]!, l[6]!, l[7]!, l[8]!, l[9]!, l[10]!,
      l[11]!, l[12]!, l[13]!, l[14]!, l[15]!, l[16]!, l[17]!, l[18]!, l[19]!] := by
  match l, h with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17,
        x18, x19], _ =>
    rfl

theorem words_of.spec (h : Array Std.U8 20#usize) :
    lanes.words_of h ⦃ w => Holds w (bytes h.val) ⦄ := by
  unfold lanes.words_of
  simp (disch := simp) only [lift, bind_ok, index_eq, WP.spec_ok]
  rw [list20 h.val (by simp)]
  exact words_make ..

theorem hash_of.spec (w : Array Std.U64 3#usize) (h : Bytes) (hw : Holds w h) :
    lanes.hash_of w ⦃ r => bytes r.val = h ⦄ := by
  unfold lanes.hash_of
  obtain ⟨a, b, c, rfl⟩ := array3 w
  have ha := u64_to_le_bytes a
  have hb := u64_to_le_bytes b
  have hc := u32_to_le_bytes c
  rw [hw.1]
  change _ ⦃ r => _ = Keccak.wordBytes (word a) ++ Keccak.wordBytes (word b) ++
    (Keccak.wordBytes (word c)).take 4 ⦄
  rw [← ha, ← hb, ← hc]
  simp (disch := simp) only [lift, bind_ok, index_eq, WP.spec_ok]
  change bytes [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _
  change bytes ((List.range 8).map ((core.num.U64.to_le_bytes a).val[·]!) ++
    (List.range 8).map ((core.num.U64.to_le_bytes b).val[·]!) ++
    (List.range 4).map ((core.num.U32.to_le_bytes (UScalar.cast .U32 c)).val[·]!)) = _
  generalize core.num.U64.to_le_bytes a = x
  generalize core.num.U64.to_le_bytes b = y
  generalize core.num.U32.to_le_bytes (UScalar.cast .U32 c) = z
  obtain ⟨x, hx, rfl⟩ := array_eq_make x
  obtain ⟨y, hy, rfl⟩ := array_eq_make y
  obtain ⟨z, hz, rfl⟩ := array_eq_make z
  match x, hx, y, hy, z, hz with
  | [x0, x1, x2, x3, x4, x5, x6, x7], hx, [y0, y1, y2, y3, y4, y5, y6, y7], hy,
      [z0, z1, z2, z3], hz => rfl

theorem Holds.length {w : Array Std.U64 3#usize} {h : Bytes} (hw : Holds w h) : h.length = 20 := by
  rw [hw.1]; simp [valueBytes, Keccak.wordBytes]

theorem Lawful.Holds.length {v : Array S 3#usize} {k : ℕ} {h : Bytes} (hv : K.Holds v k h) :
    h.length = 20 := by
  rw [hv.1]; simp [valueBytes, Keccak.wordBytes]

theorem word_injective : Function.Injective word := fun x y h ↦ by
  cases x; cases y; simp_all [word]

/-- Two values in words are equal exactly if their bytes are. -/
theorem Holds.eq_iff {v w : Array Std.U64 3#usize} {g h : Bytes} (hv : Holds v g) (hw : Holds w h) :
    v = w ↔ g = h := by
  constructor
  · rintro rfl; rw [hv.1, hw.1]
  · rintro rfl
    obtain ⟨a, b, c, rfl⟩ := array3 v
    obtain ⟨a', b', c', rfl⟩ := array3 w
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
      b19, rfl, h0, h1, h2⟩ := value_bytes hv
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e, h0', h1', h2'⟩ :=
      value_bytes hw
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl⟩ := e
    obtain rfl : a = a' := word_injective (h0.trans h0'.symm)
    obtain rfl : b = b' := word_injective (h1.trans h1'.symm)
    obtain rfl : c = c' := word_injective (h2.trans h2'.symm)
    rfl

theorem swap.spec (x : Std.U32) : lanes.swap x ⦃ r => word r = field x.val ⦄ := by
  unfold lanes.swap
  simp only [lift, bind_ok, WP.spec_ok]
  rw [u32_from_be_bytes, field, ← to_be_bytes.spec]
  congr 1
  simp only [bytes, core.num.U32.to_le_bytes, core.num.U32.to_be_bytes, Array.from_val,
    BitVec.toBEBytes, List.map_reverse]

theorem lanes_splat.spec (w : Array Std.U64 3#usize) (h : Bytes) (hw : Holds w h) :
    lanes.splat L w ⦃ r => ∀ k < K.width, K.Holds r k h ⦄ := by
  unfold lanes.splat
  obtain ⟨a, b, c, rfl⟩ := array3 w
  refine WP.spec_bind (Array.index_usize_spec _ _ (by simp)) fun x hx ↦ ?_
  refine WP.spec_bind (K.splat _) fun x' hx' ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec _ _ (by simp)) fun y hy ↦ ?_
  refine WP.spec_bind (K.splat _) fun y' hy' ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec _ _ (by simp)) fun z hz ↦ ?_
  refine WP.spec_bind (K.splat _) fun z' hz' ↦ ?_
  rw [WP.spec_ok]
  intro k hk
  subst hx hy hz
  rw [K.holds_make, hx' k hk, hy' k hk, hz' k hk]
  exact hw

theorem lanes_lane.spec (v : Array S 3#usize) (k : Std.Usize) (h : Bytes) (hk : k.val < K.width)
    (hv : K.Holds v k.val h) : lanes.lane L v k ⦃ w => Holds w h ⦄ := by
  unfold lanes.lane
  obtain ⟨a, b, c, rfl⟩ := array3 v
  refine WP.spec_bind (Array.index_usize_spec _ _ (by simp)) fun x hx ↦ ?_
  refine WP.spec_bind (K.get _ k hk) fun x' hx' ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec _ _ (by simp)) fun y hy ↦ ?_
  refine WP.spec_bind (K.get _ k hk) fun y' hy' ↦ ?_
  refine WP.spec_bind (Array.index_usize_spec _ _ (by simp)) fun z hz ↦ ?_
  refine WP.spec_bind (K.get _ k hk) fun z' hz' ↦ ?_
  rw [WP.spec_ok]
  subst hx hy hz
  rw [holds_make, hx', hy', hz']
  exact hv

end libxmss.Proofs
