import Libxmss.Proofs.Tree
import Libxmss.Proofs.Sign.Path

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

open SignVerify

/-- `sign` returns the specification's signature, or `None` where it gives none. -/
theorem sign.spec (k : scheme.SecretKey) (hk : Valid k) (e : Std.U32) (m : Array Std.U8 40#usize) :
    scheme.sign k e m ⦃ o =>
      o.map (fun s ↦ bytes s.val) = run (Spec.sign (secretKey k) e.val (bytes m.val)) ⦄ := by
  have hb := hk.b_le
  have hm : (bytes m.val).length = MSG_LEN := by rw [bytes_length]; simp [MSG_LEN]
  unfold scheme.sign scheme.signature
  simp only [VALUES_LEN_eq, N_eq, bind_ok, lift,
    usize_add (a := 4#usize) (b := 20#usize) (c := 24#usize) (by simp),
    usize_add (a := 24#usize) (b := 1600#usize) (c := 1624#usize) (by simp)]
  refine WP.spec_bind (U64.ShiftLeft_spec 1#u64 k.b (by omega)) fun i1 hi1 ↦ ?_
  replace hi1 : i1.val = 2 ^ k.b.val := by
    have h1 : 2 ^ k.b.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hb
    rw [hi1.1, Nat.shiftLeft_eq, show (1#u64 : Std.U64).val = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt]
    scalar_tac
  have hcast : (UScalar.cast .U64 e).val = e.val := by simp
  by_cases he : 2 ^ k.b.val ≤ e.val
  · have hi : UScalar.cast .U64 e ≥ i1 := by
      show i1.val ≤ (UScalar.cast .U64 e).val
      rw [hi1, hcast]; exact he
    have hs : (bytes m.val).length ≠ MSG_LEN ∨ 2 ^ (secretKey k).b ≤ e.val := .inr he
    rw [ite_eq_left hi, WP.spec_ok, Spec.sign, ite_eq_left hs, run_pure]
    rfl
  have hi : ¬ UScalar.cast .U64 e ≥ i1 := by
    show ¬ i1.val ≤ (UScalar.cast .U64 e).val
    rw [hi1, hcast]; exact he
  have hs : ¬((bytes m.val).length ≠ MSG_LEN ∨ 2 ^ (secretKey k).b ≤ e.val) := by
    rintro (h | h)
    · exact h hm
    · exact he h
  rw [ite_eq_right hi, Spec.sign, ite_eq_right hs]
  refine WP.spec_bind Sponge.new.spec fun s0 h0 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h0) fun s1 h1 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h1) fun s2 h2 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h2) fun s3 h3 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h3) fun s4 h4 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h4) fun s5 h5 ↦ ?_
  rw [Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice,
    Array.val_to_slice, FRAME_spec, to_be_bytes.spec, List.nil_append] at h5
  refine WP.spec_bind (Sponge.keccak256.spec 20#usize _ _ h5 (by simp)) fun first hfirst ↦ ?_
  refine WP.spec_bind (randomizer.spec k.p k.root e m first) fun o ho ↦ ?_
  rw [hfirst] at ho
  rw [run_bind, run_bind]
  have ho' := ho.symm
  change run (Spec.randomizer (secretKey k).P (secretKey k).root e.val (bytes m.val)
    (Spec.toNat ((run (Spec.keccak256 ((secretKey k).prf ++ (secretKey k).P ++ Spec.FRAME ++
      bytes m.val ++ Spec.be 4 e.val))).take N)) Spec.ATTEMPTS 0) = _ at ho'
  rw [ho']
  clear ho ho'
  match o with
  | none => simp
  | some (r, x) =>
    simp only [Option.map_some]
    refine WP.spec_bind (Array.index_mut_SliceIndexRangeToUsizeSlice _ _ (by simp))
      fun (t1, back1) ht1 ↦ ?_
    obtain ⟨-, hl1, hb1⟩ := ht1
    refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _
      (by rw [hl1, Array.length_to_slice])) fun c1 hc1 ↦ ?_
    subst hc1
    refine WP.spec_bind (Array.index_mut_SliceIndexRangeUsizeSlice.step _ _ (by simp) (by simp))
      fun (t2, back2) ht2 ↦ ?_
    obtain ⟨-, hl2, hb2⟩ := ht2
    refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _
      (by rw [hl2, Array.length_to_slice]; simp)) fun c2 hc2 ↦ ?_
    subst hc2
    refine WP.spec_bind (Array.index_mut_SliceIndexRangeUsizeSlice.step _ _ (by simp) (by simp))
      fun (t3, back3) ht3 ↦ ?_
    obtain ⟨-, hl3, hb3⟩ := ht3
    refine WP.spec_bind (open.spec k.p k.seed e x) fun values hv ↦ ?_
    refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _
      (by rw [hl3, Array.length_to_slice]; simp)) fun c3 hc3 ↦ ?_
    subst hc3
    refine WP.spec_bind (Array.index_mut_SliceIndexRangeFromUsizeSlice _ _ (by simp))
      fun (t4, back4) ht4 ↦ ?_
    obtain ⟨-, hl4, hb4⟩ := ht4
    refine WP.spec_bind (path.spec k hk e (by omega)) fun path hp ↦ ?_
    refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _
      (by rw [hl4, Array.length_to_slice]; simp)) fun c4 hc4 ↦ ?_
    subst hc4
    rw [WP.spec_ok, Option.map_some]
    have hout := four_copies (Array.repeat 2264#usize 0#u8).val (core.num.U32.to_be_bytes e).val
      r.val values.val path.val (i := 4) (j := 24) (n := 1624) (by simp) (by simp) (by simp)
      (by rw [path.property, Array.property]; rfl)
    rw [hb4, hb3, hb2, hb1]
    simp only [Array.val_to_slice]
    refine (congrArg (fun l ↦ some (bytes l)) hout).trans ?_
    rw [bytes_append, bytes_append, bytes_append, to_be_bytes.spec, hv, hp, run_bind, run_bind,
      run_bind, run_bind, run_pure]
    rfl

/-! ### Deterministic signing (G4) -/

/-- Signs the requests in order with one key, each a leaf index and a message. -/
def signAll (k : scheme.SecretKey) :
    List (Std.U32 × Array Std.U8 40#usize) → Result (List (Option (Array Std.U8 2264#usize)))
  | [] => ok []
  | (e, m) :: reqs => do
    let s ← scheme.sign k e m
    let rest ← signAll k reqs
    ok (s :: rest)

/-- Signing any list of requests with one valid key returns, for each request, exactly the
specification's signature of that request (or `None` where it gives none). So a response does not
depend on its position, on the other requests, or on how often it is repeated. -/
theorem signAll.spec (k : scheme.SecretKey) (hk : Valid k)
    (reqs : List (Std.U32 × Array Std.U8 40#usize)) :
    signAll k reqs ⦃ out =>
      out.map (·.map fun s ↦ bytes s.val) =
        reqs.map fun (e, m) ↦ run (Spec.sign (secretKey k) e.val (bytes m.val)) ⦄ := by
  induction reqs with
  | nil => rw [signAll, WP.spec_ok]; rfl
  | cons req reqs ih =>
    obtain ⟨e, m⟩ := req
    rw [signAll]
    refine WP.spec_bind (sign.spec k hk e m) fun s hs ↦ ?_
    refine WP.spec_bind ih fun rest hrest ↦ ?_
    rw [WP.spec_ok, List.map_cons, List.map_cons, hs, hrest]

/-- Rust signatures with the same bytes are equal. -/
theorem signature_ext {s t : Option (Array Std.U8 2264#usize)}
    (h : s.map (fun x ↦ bytes x.val) = t.map fun x ↦ bytes x.val) : s = t :=
  Option.map_injective (fun _ _ h ↦ (Array.eq_iff _ _).2 (bytes_injective h)) h

/-- In any two lists of requests signed with one valid key (or twice in the same list), two requests
with the same leaf index and message get the same signature, byte for byte. -/
theorem signAll.deterministic (k : scheme.SecretKey) (hk : Valid k)
    (reqs reqs' : List (Std.U32 × Array Std.U8 40#usize)) :
    ∃ out out', signAll k reqs = ok out ∧ signAll k reqs' = ok out' ∧
      out.length = reqs.length ∧ out'.length = reqs'.length ∧
      ∀ i j : ℕ, reqs[i]? = reqs'[j]? → out[i]? = out'[j]? := by
  obtain ⟨out, ho, h⟩ := exists_ok (signAll.spec k hk reqs)
  obtain ⟨out', ho', h'⟩ := exists_ok (signAll.spec k hk reqs')
  refine ⟨out, out', ho, ho', by simpa using congrArg List.length h,
    by simpa using congrArg List.length h', fun i j hij ↦ ?_⟩
  refine Option.map_injective (fun _ _ ↦ signature_ext) ?_
  rw [← List.getElem?_map, ← List.getElem?_map, h, h', List.getElem?_map, List.getElem?_map, hij]

/-- Two valid keys with the same secret key in the specification's form give equal signatures. -/
theorem sign.eq_of_secretKey_eq (k k' : scheme.SecretKey) (hk : Valid k) (hk' : Valid k')
    (h : secretKey k = secretKey k') (e : Std.U32) (m : Array Std.U8 40#usize) :
    ∃ s, scheme.sign k e m = ok s ∧ scheme.sign k' e m = ok s := by
  obtain ⟨s, hs, h1⟩ := exists_ok (sign.spec k hk e m)
  obtain ⟨s', hs', h2⟩ := exists_ok (sign.spec k' hk' e m)
  obtain rfl : s = s' := signature_ext (by rw [h1, h2, h])
  exact ⟨s, hs, hs'⟩

end libxmss.Proofs
