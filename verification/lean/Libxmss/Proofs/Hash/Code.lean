import Libxmss.Proofs.Hash.Sponge
import Libxmss.Proofs.Keccak

/-! # The Rust sponge, byte by byte

Each Rust function of `sponge.rs` returns what the byte-by-byte sponge of `Hash/Sponge.lean` does. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Model leanXMSS.Keccak

namespace libxmss.Proofs.Hash

/-- Lane `i` of a Rust state. -/
theorem lane_state (a : Array Std.U64 25#usize) (i : ℕ) (h : i < a.val.length) :
    lane (state a) i = word a.val[i] := by
  rw [lane_eq _ _ (by simpa using h)]
  simp [state]

/-- Widening a Rust `u8` to `u64` is widening the byte. -/
theorem byte_toUInt64 (b : Std.U8) : word (UScalar.cast .U64 b) = (byte b).toUInt64 := by
  refine uint64_ext fun t ht ↦ ?_
  rw [u8_bit _ _ ht]
  change (b.bv.setWidth 64).getLsbD t = _
  rw [BitVec.getLsbD_setWidth, decide_eq_true ht, Bool.true_and]
  rfl

/-- A left shift of a bit vector is `UInt64`'s, below 64 bits. -/
theorem shiftLeft_eq (x : BitVec 64) (n : ℕ) (h : n < 64) :
    (⟨x <<< n⟩ : UInt64) = ⟨x⟩ <<< n.toUInt64 := by
  refine uint64_ext fun t ht ↦ ?_
  rw [shl_bit _ _ _ h ht, BitVec.getLsbD_shiftLeft]
  by_cases hnt : n ≤ t
  · simp [ht, hnt, Nat.not_lt.2 hnt]
  · simp [hnt, Nat.lt_of_not_le hnt]

/-- A right shift of a bit vector is `UInt64`'s, below 64 bits. -/
theorem shiftRight_eq (x : BitVec 64) (n : ℕ) (h : n < 64) :
    (⟨x >>> n⟩ : UInt64) = ⟨x⟩ >>> n.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have h : n % 18446744073709551616 % 64 = n := by omega
  simp [h]

/-- Casting a small `usize` to `u32` keeps its value. -/
theorem cast_u32 (m : Std.Usize) (h : m.val < 8) : (UScalar.cast .U32 m).val = m.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq .U32 m (by simp; omega)

/-- `xor_byte` XORs a byte into the state. -/
theorem xor_byte.spec (a : Array Std.U64 25#usize) (j : Std.Usize) (b : Std.U8) (hj : j.val < 136) :
    sponge.xor_byte a j b ⦃ r => state r = xorByte (state a) j.val (byte b) ⦄ := by
  unfold sponge.xor_byte
  step as ⟨x, hx⟩
  step as ⟨m, hm⟩
  step as ⟨m', hm'⟩
  step as ⟨n, hn⟩
  step as ⟨y, hy, hy'⟩
  step as ⟨q, hq⟩
  step as ⟨l, hl⟩
  step as ⟨z, hz, hz'⟩
  step as ⟨r, hr⟩
  have hn8 : n.val = 8 * (j.val % 8) := by
    rw [hn, hm', cast_u32 m (by omega), hm]
  have hzw : word z = word l ^^^ ((byte b).toUInt64 <<< (8 * (j.val % 8)).toUInt64) := by
    rw [← byte_toUInt64, ← hx, word, word, word, ← shiftLeft_eq _ _ (by omega), ← hn8, ← hy']
    exact congrArg UInt64.ofBitVec hz'
  refine Vector.ext fun i hi ↦ ?_
  have hi' : i < a.val.length := by simpa using hi
  subst hr
  simp only [xorByte, Vector.getElem_ofFn, lane_state a i hi', ← hq]
  simp only [state, Vector.getElem_mk, List.getElem_toArray, List.getElem_map, Array.set_val_eq,
    List.getElem_set]
  by_cases h : i = q.val
  · subst h
    simp only [ite_true, hzw, hl]
  · simp only [h, Ne.symm h, ite_false]


/-- `byte_at` reads a byte of the state. -/
theorem byte_at.spec (a : Array Std.U64 25#usize) (j : Std.Usize) (hj : j.val < 136) :
    sponge.byte_at a j ⦃ r => byte r = stateByte (state a) j.val ⦄ := by
  unfold sponge.byte_at
  step as ⟨q, hq⟩
  step as ⟨l, hl⟩
  step as ⟨m, hm⟩
  step as ⟨m', hm'⟩
  step as ⟨n, hn⟩
  step as ⟨y, hy, hy'⟩
  have hn8 : n.val = 8 * (j.val % 8) := by
    rw [hn, hm', cast_u32 m (by omega), hm]
  have hyw : word y = lane (state a) (j.val / 8) >>> (8 * (j.val % 8)).toUInt64 := by
    have hq' : j.val / 8 < a.val.length := by simp; omega
    simp only [hq] at hl
    rw [lane_state a _ hq', ← hl, word, word, ← shiftRight_eq _ _ (by omega), ← hn8, ← hy']
  rw [stateByte, ← hyw]
  apply UInt8.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_toUInt8]
  rfl

/-- `absorb` absorbs byte by byte, from byte `i` of its input on. -/
theorem absorb_loop.spec (n : ℕ) : ∀ (s : sponge.Sponge) (x : Slice Std.U8) (i : Std.Usize),
    s.at.val < 136 → i.val + n = x.val.length →
    sponge.Sponge.absorb_loop s x i ⦃ r => r.at.val < 136 ∧
      (state r.state, r.at.val) =
        (bytes (x.val.drop i.val)).foldl absorbByte (state s.state, s.at.val) ⦄ := by
  induction n with
  | zero =>
    intro s x i hs hi
    have h : ¬ i < Slice.len x := by scalar_tac
    rw [sponge.Sponge.absorb_loop]
    simp only [h, ite_false, WP.spec_ok]
    refine ⟨hs, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ n ih =>
    intro s x i hs hi
    have h : i < Slice.len x := by scalar_tac
    have hx : i.val < x.val.length := by omega
    rw [sponge.Sponge.absorb_loop]
    simp only [h, ite_true]
    refine WP.spec_bind (Slice.index_usize_spec x i hx) fun b hb ↦ ?_
    refine WP.spec_bind (xor_byte.spec s.state s.at b hs) fun a ha ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k hk ↦ ?_
    have hk : k.val = s.at.val + 1 := by simpa using hk
    have hd : bytes (x.val.drop i.val) = byte b :: bytes (x.val.drop (i.val + 1)) := by
      rw [List.drop_eq_getElem_cons hx, hb]; rfl
    refine WP.spec_bind (Pₘ := fun p : Std.Array U64 25#usize × Std.Usize ↦ p.2.val < 136 ∧
      (state p.1, p.2.val) = absorbByte (state s.state, s.at.val) (byte b)) ?_ ?_
    · have hR : k = sponge.RATE ↔ s.at.val + 1 = 136 := by
        rw [← hk, sponge.RATE]; scalar_tac
      by_cases hc : k = sponge.RATE
      · rw [ite_eq_left hc]
        refine WP.spec_bind (keccak_f.spec a) fun a' ha' ↦ ?_
        rw [WP.spec_ok]
        refine ⟨by simp, ?_⟩
        rw [absorbByte, ite_eq_left (hR.1 hc), ha', ha]
        rfl
      · rw [ite_eq_right hc, WP.spec_ok]
        have hc' := mt hR.2 hc
        refine ⟨by simp only; omega, ?_⟩
        rw [absorbByte, ite_eq_right hc', ← ha, ← hk]
    · rintro ⟨a', k'⟩ ⟨hk', he⟩
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
      have hi' : i'.val = i.val + 1 := by simpa using hi'
      refine WP.spec_mono (ih ⟨a', k'⟩ x i' hk' (by omega)) fun r hr ↦ ⟨hr.1, ?_⟩
      rw [hr.2, hd, List.foldl_cons, ← he, hi']

/-- `pad` XORs the two padding bytes and permutes. -/
theorem pad.spec (s : sponge.Sponge) (first : Std.U8) (h : s.at.val < 136) :
    sponge.Sponge.pad s first ⦃ r => r.at.val = 0 ∧ state r.state =
      keccakF1600 (xorByte (xorByte (state s.state) s.at.val (byte first)) 135 0x80) ⦄ := by
  unfold sponge.Sponge.pad
  refine WP.spec_bind (xor_byte.spec s.state s.at first h) fun a ha ↦ ?_
  refine WP.spec_bind (Pₘ := fun i : Std.Usize ↦ i.val = 135) ?_ fun i hi ↦ ?_
  · rw [sponge.RATE]
    step as ⟨i, hi⟩
    omega
  refine WP.spec_bind (xor_byte.spec a i 128#u8 (by omega)) fun b hb ↦ ?_
  refine WP.spec_bind (keccak_f.spec b) fun c hc ↦ ?_
  rw [WP.spec_ok]
  refine ⟨by simp, ?_⟩
  rw [hc, hb, ha, hi]
  rfl

/-- `squeeze` writes the next bytes of the output, from byte `i` on. `s0` is the state after the
padding, permuted `q` times so far. -/
theorem squeeze_loop.spec {L : Std.Usize} (s0 : KeccakState) (n : ℕ) :
    ∀ (s : sponge.Sponge) (out : Array Std.U8 L) (i : Std.Usize) (q : ℕ),
    i.val + n = L.val → s.at.val ≤ 136 → i.val = 136 * q + s.at.val →
    state s.state = keccakF1600^[q] s0 →
    (∀ j (hj : j < out.val.length), j < i.val → byte out.val[j] = outByte s0 j) →
    sponge.Sponge.squeeze_loop s out i ⦃ r => bytes r.val = (List.range L.val).map (outByte s0) ⦄ := by
  induction n with
  | zero =>
    intro s out i q hi _ _ _ ho
    have h : ¬ i < L := by scalar_tac
    rw [sponge.Sponge.squeeze_loop]
    simp only [h, ite_false, WP.spec_ok]
    refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
    have hj : j < L.val := by simpa using h2
    simp only [bytes, List.getElem_map, List.getElem_range]
    exact ho j (by simpa using hj) (by omega)
  | succ n ih =>
    intro s out i q hi hat hq hs ho
    have h : i < L := by scalar_tac
    rw [sponge.Sponge.squeeze_loop]
    simp only [h, ite_true]
    refine WP.spec_bind (Pₘ := fun p : Std.Array U64 25#usize × Std.Usize ↦ ∃ q', p.2.val < 136 ∧
      i.val = 136 * q' + p.2.val ∧ state p.1 = keccakF1600^[q'] s0) ?_ ?_
    · have hR : s.at = sponge.RATE ↔ s.at.val = 136 := by
        rw [sponge.RATE]; scalar_tac
      by_cases hc : s.at = sponge.RATE
      · rw [ite_eq_left hc]
        refine WP.spec_bind (keccak_f.spec s.state) fun a' ha' ↦ ?_
        rw [WP.spec_ok]
        have := hR.1 hc
        refine ⟨q + 1, by simp, by simp; omega, ?_⟩
        rw [ha', hs, Function.iterate_succ_apply']
      · rw [ite_eq_right hc, WP.spec_ok]
        have hc' := mt hR.2 hc
        exact ⟨q, by simp only; omega, hq, hs⟩
    · rintro ⟨a, k⟩ ⟨q', hk, hq', ha⟩
      simp only at hk hq' ha
      refine WP.spec_bind (byte_at.spec a k hk) fun b hb ↦ ?_
      refine WP.spec_bind (Array.update_spec out i b (by scalar_tac)) fun out' hout ↦ ?_
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k' hk' ↦ ?_
      refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i' hi' ↦ ?_
      have hk' : k'.val = k.val + 1 := by simpa using hk'
      have hi' : i'.val = i.val + 1 := by simpa using hi'
      refine ih ⟨a, k'⟩ out' i' q' (by omega) (by simp only; omega) (by simp only; omega) ha ?_
      intro j hj hji
      subst hout
      simp only [Array.set_val_eq, List.getElem_set]
      split_ifs with hij
      · have h1 : j / 136 = q' := by omega
        have h2 : j % 136 = k.val := by omega
        rw [hb, ha, outByte, h1, h2]
      · exact ho j (by simpa using hj) (by omega)

/-- `squeeze` returns the first `L` bytes of the output. -/
theorem squeeze.spec (L : Std.Usize) (s : sponge.Sponge) (h : s.at.val = 0) :
    sponge.Sponge.squeeze L s
      ⦃ r => bytes r.val = (List.range L.val).map (outByte (state s.state)) ⦄ :=
  squeeze_loop.spec (state s.state) L.val s _ 0#usize 0 (by simp) (by omega) (by simp [h]) rfl
    fun j _ hj ↦ by simp at hj


end libxmss.Proofs.Hash
