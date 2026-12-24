import Libxmss.Proofs.Run

/-! # Bytes, constants and comparisons

What `verify` and `sign` need about Rust's library functions, in the specification's terms. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs.SignVerify

/-- The number of a byte. -/
theorem byte_toNat (x : Std.U8) : (byte x).toNat = x.bv.toNat := rfl

/-- The number of little-endian bytes. -/
theorem fromLEBytes_toNat (l : List (BitVec 8)) :
    (BitVec.fromLEBytes l).toNat = l.foldr (fun b n ↦ b.toNat + 256 * n) 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : b.toNat < 2 ^ 8 := b.isLt
    have hn : (BitVec.fromLEBytes l).toNat < 2 ^ (8 * l.length) := (BitVec.fromLEBytes l).isLt
    have hp : 2 ^ (8 * (b :: l).length) = 256 * 2 ^ (8 * l.length) := by
      rw [List.length_cons, Nat.mul_succ, Nat.pow_add]; omega
    have hq : 0 < 2 ^ (8 * l.length) := by positivity
    rw [List.foldr_cons, ← ih, BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, hp, Nat.mod_eq_of_lt (a := b.toNat) (by omega),
      Nat.mod_eq_of_lt (a := (BitVec.fromLEBytes l).toNat) (by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq, Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
    omega

/-- `u32::from_be_bytes` is the specification's `toNat`. -/
theorem from_be_bytes.spec (a : Array Std.U8 4#usize) :
    (core.num.U32.from_be_bytes a).val = Spec.toNat (bytes a.val) := by
  have h : (core.num.U32.from_be_bytes a).val
      = (BitVec.fromBEBytes (a.val.map U8.bv)).toNat := by
    unfold core.num.U32.from_be_bytes UScalar.val
    rfl
  rw [h, BitVec.fromBEBytes, BitVec.toNat_cast, fromLEBytes_toNat, List.foldr_reverse,
    List.foldl_map, Spec.toNat, bytes, List.foldl_map]
  congr 1
  funext n x
  rw [byte_toNat, Nat.add_comm]

/-- Comparing item by item compares the byte strings. -/
theorem allM_eq (f : Std.U8 × Std.U8 → Result Bool) (hf : ∀ x y, f (x, y) = ok (decide (x = y))) :
    ∀ l l' : List Std.U8, l.length = l'.length →
      List.allM f (l.zip l') = ok (bytes l == bytes l')
  | [], [], _ => rfl
  | x :: l, y :: l', h => by
    rw [List.zip_cons_cons, List.allM_cons, hf, allM_eq f hf l l' (by simpa using h)]
    by_cases hxy : x = y
    · subst hxy; simp [bytes]
    · have : (byte x == byte y) = false := by
        refine beq_eq_false_iff_ne.2 fun h ↦ hxy ?_
        simpa using @bytes_injective [x] [y] (by simp [bytes, h])
      simp only [bytes, List.map_cons, List.cons_beq_cons, this, Bool.false_and]
      simp [hxy]
      rfl

/-- `==` on byte arrays compares the specification's byte strings. -/
theorem array_eq.spec {n : Std.Usize} (a b : Array Std.U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b
      ⦃ r => r = (bytes a.val == bytes b.val) ⦄ := by
  rw [core.array.equality.PartialEqArray.eq, ite_eq_left (by simp),
    allM_eq _ (fun x y ↦ ?_) _ _ (by simp), WP.spec_ok]
  simp [liftFun2, core.cmp.impls.PartialEqU8.ne, UScalar.eq_equiv]

/-- A computation with a specification returns a value that meets it. -/
theorem exists_ok {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ r => P r ⦄) :
    ∃ r, x = ok r ∧ P r := by
  cases x <;> simp_all

/-- A computation that returns `c` is `ok c`. -/
theorem eq_ok_of_spec {α : Type} {m : Result α} {c : α} (h : m ⦃ r => r = c ⦄) : m = ok c := by
  cases m <;> simp_all

/-- A product of `usize` constants. -/
theorem usize_mul {a b c : Std.Usize} (h : a.val * b.val = c.val) : a * b = ok c :=
  eq_ok_of_spec (WP.spec_mono (UScalar.mul_spec (by rw [h]; scalar_tac)) fun r hr ↦ by scalar_tac)

/-- A sum of `usize` constants. -/
theorem usize_add {a b c : Std.Usize} (h : a.val + b.val = c.val) : a + b = ok c :=
  eq_ok_of_spec (WP.spec_mono (UScalar.add_spec (by rw [h]; scalar_tac)) fun r hr ↦ by scalar_tac)

/-! ### The values of the constants -/

theorem N_eq : hash.N = 20#usize := by unfold hash.N; rfl

theorem PUBLIC_KEY_LEN_eq : scheme.PUBLIC_KEY_LEN = ok 40#usize := by
  unfold scheme.PUBLIC_KEY_LEN; rw [N_eq]; exact usize_mul (by simp)

theorem VALUES_LEN_eq : wots.VALUES_LEN = ok 1600#usize := by
  unfold wots.VALUES_LEN wots.V; rw [N_eq]; exact usize_mul (by simp)

theorem PATH_LEN_eq : tree.PATH_LEN = ok 640#usize := by
  unfold tree.PATH_LEN; rw [N_eq]; exact usize_mul (by simp)

theorem SIGNATURE_LEN_eq : scheme.SIGNATURE_LEN = ok 2264#usize := by
  unfold scheme.SIGNATURE_LEN
  rw [N_eq, VALUES_LEN_eq, PATH_LEN_eq, usize_add (c := 24#usize) (by simp)]
  simp only [bind_ok]
  rw [usize_add (c := 1624#usize) (by simp)]
  simp only [bind_ok]
  exact usize_add (by simp)

/-- Copying a slice over a whole array gives an array of the slice's bytes. -/
theorem from_slice_bytes {n : Std.Usize} (a : Array Std.U8 n) (s : Slice Std.U8)
    (h : s.length = n.val) : (Array.from_slice a s).val = s.val :=
  Array.from_slice_val a s (by simpa using h)

end libxmss.Proofs.SignVerify
