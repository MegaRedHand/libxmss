import Libxmss.Proofs.Hash.Code

/-!
# The Rust sponge and tweakable hash are the specification's

For every input, the functions of `sponge.rs` and `hash.rs`, as Aeneas translates them, return
without panicking, and return what `leanXMSS.Spec` returns over Keccak-f[1600].
-/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Model libxmss.Proofs.Hash

namespace libxmss.Proofs

/-- The sponge has absorbed exactly the bytes `d`: its state and its position are those reached from
the zero state by absorbing `d` byte by byte (`absorbByte`). `absorb_pad` proves that this, once
padded, is the specification's absorption of `d`. -/
def Absorbed (s : sponge.Sponge) (d : Bytes) : Prop :=
  s.at.val < 136 ∧
    (state s.state, s.at.val) = d.foldl absorbByte ((Vector.replicate 25 0 : KeccakState), 0)

/-- Padding and squeezing `L` bytes, against the specification's absorption. -/
private theorem pad_squeeze (L : Std.Usize) (s : sponge.Sponge) (d : Bytes) (first : Std.U8)
    (h : Absorbed s d) :
    (do let t ← sponge.Sponge.pad s first; sponge.Sponge.squeeze L t) ⦃ r =>
      bytes r.val = (List.range L.val).map (outByte (run (Keccak.absorbWith queryPermutation
        (byte first) (d.length / 136) (Vector.replicate 25 0) d))) ⦄ := by
  refine WP.spec_bind (pad.spec s first h.1) fun t ht ↦ ?_
  refine WP.spec_mono (squeeze.spec L t ht.1) fun r hr ↦ ?_
  rw [hr, ht.2, ← absorb_pad _ _ _ _ rfl, ← h.2]

/-- A new sponge has absorbed nothing. -/
theorem Sponge.new.spec : sponge.Sponge.new ⦃ s => Absorbed s [] ⦄ := by
  unfold sponge.Sponge.new
  rw [WP.spec_ok]
  refine ⟨by simp, Prod.ext ?_ (by simp)⟩
  refine Vector.ext fun i hi ↦ ?_
  simp only [state, Array.repeat_val, List.map_replicate, List.foldl_nil, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_replicate, Vector.getElem_replicate]
  rfl

/-- `absorb` appends its input to what was absorbed. -/
theorem Sponge.absorb.spec (s : sponge.Sponge) (d : Bytes) (x : Slice Std.U8) (h : Absorbed s d) :
    sponge.Sponge.absorb s x ⦃ s' => Absorbed s' (d ++ bytes x.val) ⦄ := by
  refine WP.spec_mono (absorb_loop.spec x.val.length s x 0#usize h.1 (by simp)) fun r hr ↦ ?_
  refine ⟨hr.1, ?_⟩
  rw [hr.2, h.2, List.foldl_append]
  rfl

/-- `keccak256` returns the first `L` bytes of the specification's digest. -/
theorem Sponge.keccak256.spec (L : Std.Usize) (s : sponge.Sponge) (d : Bytes) (h : Absorbed s d)
    (hL : L.val ≤ 32) :
    sponge.Sponge.keccak256 L s ⦃ r => bytes r.val = (run (Spec.keccak256 d)).take L.val ⦄ := by
  refine WP.spec_mono (pad_squeeze L s d 1#u8 h) fun r hr ↦ ?_
  rw [hr, run_keccak256, ← List.map_take, List.take_range, Nat.min_eq_left hL]
  rfl

/-- `shake256` returns the specification's SHAKE256 output of `L` bytes. -/
theorem Sponge.shake256.spec (L : Std.Usize) (s : sponge.Sponge) (d : Bytes) (h : Absorbed s d) :
    sponge.Sponge.shake256 L s ⦃ r => bytes r.val = run (Spec.shake256 d L.val) ⦄ := by
  refine WP.spec_mono (pad_squeeze L s d 31#u8 h) fun r hr ↦ ?_
  rw [hr, run_shake256]
  rfl

/-- The value of a byte made from its bits. -/
private theorem toNat_byte_mk (b : BitVec 8) : (byte (@UScalar.mk .U8 b)).toNat = b.toNat := rfl

/-- The four big-endian bytes of a 32-bit word. -/
private theorem toBEBytes_32 (b : BitVec 32) : b.toBEBytes =
    [(b >>> 24).setWidth 8, (b >>> 16).setWidth 8, (b >>> 8).setWidth 8, b.setWidth 8] := by
  have u : ∀ {w : ℕ} (b : BitVec w), 0 < w →
      b.toLEBytes = b.setWidth 8 :: ((b >>> 8).setWidth (w - 8)).toLEBytes := fun b h ↦ by
    rw [BitVec.toLEBytes, ite_eq_left h]
  have z : ∀ b : BitVec (32 - 8 - 8 - 8 - 8), b.toLEBytes = [] := fun b ↦ by
    rw [BitVec.toLEBytes, ite_eq_right (by decide)]
  rw [BitVec.toBEBytes, u b (by decide), u (w := 32 - 8) _ (by decide),
    u (w := 32 - 8 - 8) _ (by decide), u (w := 32 - 8 - 8 - 8) _ (by decide), z]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega

/-- Rust's `to_be_bytes` is the specification's big-endian encoding. -/
theorem to_be_bytes.spec (x : Std.U32) :
    bytes (core.num.U32.to_be_bytes x).val = Spec.be 4 x.val := by
  have h : (core.num.U32.to_be_bytes x).val = x.bv.toBEBytes.map (@UScalar.mk .U8) := by
    simp only [core.num.U32.to_be_bytes, Array.from_val, UScalarTy.U8_numBits_eq]
  rw [h, toBEBytes_32]
  have hx : x.bv.toNat = x.val := rfl
  have he : Spec.be 4 x.val = [(x.val / 256 ^ 3).toUInt8, (x.val / 256 ^ 2).toUInt8,
      (x.val / 256 ^ 1).toUInt8, (x.val / 256 ^ 0).toUInt8] := rfl
  rw [he]
  simp only [bytes, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toNat_inj.1
    simp only [toNat_byte_mk, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hx,
      Nat.shiftRight_eq_div_pow, Nat.toUInt8, UInt8.toNat_ofNat']
    omega

/-- `address` is the specification's compressed address. -/
theorem address.spec (kind : Std.U8) (k a b : Std.U32) :
    hash.address kind k a b ⦃ r => bytes r.val = Spec.adrs kind.val k.val a.val b.val ⦄ := by
  unfold hash.address
  simp only [lift, bind_ok]
  have hk := to_be_bytes.spec k
  have ha := to_be_bytes.spec a
  have hb := to_be_bytes.spec b
  generalize core.num.U32.to_be_bytes k = k' at hk ⊢
  generalize core.num.U32.to_be_bytes a = a' at ha ⊢
  generalize core.num.U32.to_be_bytes b = b' at hb ⊢
  iterate 12 refine WP.spec_bind (Array.index_usize_spec _ _ (by simp)) fun _ h ↦ ?_; subst h
  have h4 : ∀ l : Array Std.U8 4#usize, bytes l.val = [byte (l.val[0]'(by simp)),
      byte (l.val[1]'(by simp)), byte (l.val[2]'(by simp)), byte (l.val[3]'(by simp))] := fun l ↦
    List.ext_getElem (by simp) fun i h1 h2 ↦ by
      have : i < 4 := by simpa using h2
      rw [show (bytes l.val)[i] = byte (l.val[i]'(by simpa using this)) by simp [bytes]]
      interval_cases i <;> rfl
  have hkind : Spec.be 1 kind.val = [byte kind] := by
    have : Spec.be 1 kind.val = [(kind.val / 256 ^ 0).toUInt8] := rfl
    rw [this, pow_zero, Nat.div_one]
    exact congrArg (fun x ↦ [x]) (UInt8.toNat_inj.1 (Nat.mod_eq_of_lt kind.bv.isLt))
  rw [WP.spec_ok, Spec.adrs, hkind, ← hk, ← ha, ← hb, h4 k', h4 a', h4 b', Array.make_val]
  rfl

/-- An array as a slice holds the same bytes. -/
private theorem val_to_slice {n : Std.Usize} (a : Array Std.U8 n) : a.to_slice.val = a.val := by
  simp [Array.to_slice]

/-- `th` is the specification's tweakable hash. -/
theorem th.spec (p : Array Std.U8 20#usize) (a : Array Std.U8 22#usize) (x : Slice Std.U8) :
    hash.th p a x ⦃ r => bytes r.val = run (Spec.th (bytes p.val) (bytes a.val) (bytes x.val)) ⦄ := by
  unfold hash.th
  refine WP.spec_bind Sponge.new.spec fun s0 h0 ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h0) fun s1 h1 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h1) fun s2 h2 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h2) fun s3 h3 ↦ ?_
  refine WP.spec_mono (Sponge.keccak256.spec _ _ _ h3 (by simp)) fun r hr ↦ ?_
  simp only [hr, Spec.th, run_map, val_to_slice, List.nil_append]
  rfl

/-- `th2` is the specification's tweakable hash of a concatenation. -/
theorem th2.spec (p : Array Std.U8 20#usize) (a : Array Std.U8 22#usize)
    (x y : Array Std.U8 20#usize) :
    hash.th2 p a x y ⦃ r =>
      bytes r.val = run (Spec.th (bytes p.val) (bytes a.val) (bytes x.val ++ bytes y.val)) ⦄ := by
  unfold hash.th2
  refine WP.spec_bind Sponge.new.spec fun s0 h0 ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h0) fun s1 h1 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h1) fun s2 h2 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h2) fun s3 h3 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h3) fun s4 h4 ↦ ?_
  refine WP.spec_mono (Sponge.keccak256.spec _ _ _ h4 (by simp)) fun r hr ↦ ?_
  simp only [hr, Spec.th, run_map, val_to_slice, List.nil_append, ← List.append_assoc]
  rfl

/-- `secrets` is the specification's SHAKE256 of the parameter, the address and the seed. -/
theorem secrets.spec (L : Std.Usize) (p : Array Std.U8 20#usize) (a : Array Std.U8 22#usize)
    (seed : Array Std.U8 32#usize) :
    hash.secrets L p a seed ⦃ r =>
      bytes r.val = run (Spec.shake256 (bytes p.val ++ bytes a.val ++ bytes seed.val) L.val) ⦄ := by
  unfold hash.secrets
  refine WP.spec_bind Sponge.new.spec fun s0 h0 ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h0) fun s1 h1 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h1) fun s2 h2 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h2) fun s3 h3 ↦ ?_
  simp only [val_to_slice, List.nil_append] at h3
  exact Sponge.shake256.spec _ _ _ h3

/-- `hash_at` returns the 20 bytes from byte `i` on. -/
theorem hash_at.spec (x : Slice Std.U8) (i : Std.Usize) (h : i.val + 20 ≤ x.length) :
    hash.hash_at x i ⦃ r => r.val = (x.val.drop i.val).take 20 ⦄ := by
  unfold hash.hash_at
  rw [hash.N]
  step as ⟨s, back, hs, hback⟩
  step as ⟨e, he⟩
  step as ⟨y, hy, hyl⟩
  step as ⟨z, hz⟩
  rw [hz, hback, Array.from_slice_val _ _ (by simpa [Slice.length, he] using hyl), hy, List.slice,
    he, Nat.add_sub_cancel_left]

/-- `FRAME` is the specification's framing of the context. -/
theorem FRAME_spec : bytes hash.FRAME.val = Spec.FRAME := by
  rw [hash.FRAME]
  decide +kernel

end libxmss.Proofs
