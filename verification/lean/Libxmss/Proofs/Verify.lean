import Libxmss.Proofs.Tree
import Libxmss.Proofs.Verify.Bytes

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

open SignVerify

/-- `verify` returns the specification's verdict, on byte strings of any length. -/
theorem verify.spec (pk m sig : Slice Std.U8) :
    scheme.verify pk m sig ⦃ r =>
      r = run (Spec.verify (bytes pk.val) (bytes m.val) (bytes sig.val)) ⦄ := by
  have hM : hash.MESSAGE_LEN = 40#usize := by unfold hash.MESSAGE_LEN; rfl
  unfold scheme.verify
  simp only [PUBLIC_KEY_LEN_eq, SIGNATURE_LEN_eq, VALUES_LEN_eq, N_eq, hM, bind_ok,
    usize_add (a := 4#usize) (b := 20#usize) (c := 24#usize) (by simp),
    usize_add (a := 24#usize) (b := 1600#usize) (c := 1624#usize) (by simp),
    Slice.index_SliceIndexRangeToUsizeSliceInst, Slice.index_SliceIndexRangeUsizeSliceInst,
    Slice.index_SliceIndexRangeFromUsizeSliceInst, lift, Array.to_slice_mut]
  by_cases h : pk.val.length = 40 ∧ m.val.length = 40 ∧ sig.val.length = 2264
  · obtain ⟨h1, h2, h3⟩ := h
    have e1 : (pk.len != 40#usize) = false := by simp; scalar_tac
    have e2 : (m.len != 40#usize) = false := by simp; scalar_tac
    have e3 : (sig.len != 2264#usize) = false := by simp; scalar_tac
    rw [e1, e2, e3]
    simp only [Bool.false_eq_true, ite_false]
    refine WP.spec_bind (hash_at.spec pk 0#usize (by simp [h1])) fun p hp ↦ ?_
    refine WP.spec_bind (hash_at.spec pk 20#usize (by simp [h1])) fun root hroot ↦ ?_
    refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [h2]))
      fun s1 hs1 ↦ ?_
    refine WP.spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _
      (by simp [h3])) fun s3 hs3 ↦ ?_
    refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _
      (by rw [Array.length_to_slice, hs3.2])) fun s4 hs4 ↦ ?_
    refine WP.spec_bind (hash_at.spec sig 4#usize (by simp [h3])) fun r hr ↦ ?_
    refine WP.spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ _ (by simp)
      (by simp [h3])) fun s6 hs6 ↦ ?_
    refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _
      (by rw [Array.length_to_slice, hs6.2]; simp)) fun s7 hs7 ↦ ?_
    refine WP.spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ _
      (by simp [h3])) fun s9 hs9 ↦ ?_
    refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _
      (by rw [Array.length_to_slice, hs9.2, Slice.length, h3]; simp)) fun s10 hs10 ↦ ?_
    subst hs1 hs4 hs7 hs10
    have he := from_be_bytes.spec ((Array.repeat 4#usize 0#u8).from_slice s4)
    generalize core.num.U32.from_be_bytes ((Array.repeat 4#usize 0#u8).from_slice s4) = e at he ⊢
    have hsv := from_slice_bytes (Array.repeat 40#usize 0#u8) s1 h2
    have hvv := from_slice_bytes (Array.repeat 1600#usize 0#u8) s7 (by rw [hs6.2]; simp)
    have hpv := from_slice_bytes (Array.repeat 640#usize 0#u8) s10
      (by rw [hs9.2, Slice.length, h3]; simp)
    rw [from_slice_bytes _ _ (by rw [hs3.2]), hs3.1] at he
    rw [hs6.1] at hvv
    rw [hs9.1] at hpv
    generalize (Array.repeat 40#usize 0#u8).from_slice s1 = m' at hsv ⊢
    generalize (Array.repeat 1600#usize 0#u8).from_slice s7 = values at hvv ⊢
    generalize (Array.repeat 640#usize 0#u8).from_slice s10 = path at hpv ⊢
    have hl : ¬((bytes pk.val).length ≠ 2 * N ∨ (bytes s1.val).length ≠ MSG_LEN ∨
        (bytes sig.val).length ≠ SIG) := by
      simp only [bytes_length, h1, h2, h3, N, MSG_LEN, SIG, V, H]; decide
    rw [Spec.verify, ite_eq_right hl]
    have take (n : ℕ) (l : List Std.U8) : (bytes l).take n = bytes (l.take n) := by simp [bytes]
    have drop (n : ℕ) (l : List Std.U8) : (bytes l).drop n = bytes (l.drop n) := by simp [bytes]
    have hp' : (bytes pk.val).take N = bytes p.val := by rw [take, hp]; rfl
    have hroot' : (bytes pk.val).drop N = bytes root.val := by
      rw [drop, hroot, List.take_of_length_le (by simp [h1])]; rfl
    have he' : Spec.toNat ((bytes sig.val).take 4) = e.val := by rw [take, he]; rfl
    have hr' : ((bytes sig.val).drop 4).take N = bytes r.val := by rw [drop, take, hr]; rfl
    have hv' : ((bytes sig.val).drop (4 + N)).take (V * N) = bytes values.val := by
      rw [drop, take, hvv]; rfl
    have hpath' : (bytes sig.val).drop (4 + N + V * N) = bytes path.val := by rw [drop, hpv]; rfl
    simp only [hp', hroot', he', hr', hv', hpath']
    refine WP.spec_bind (leaf_from_values.spec p root e m' r values) fun o ho ↦ ?_
    rw [hsv] at ho
    rw [run_bind, ← ho]
    cases o with
    | none => simp
    | some leaf =>
      refine WP.spec_bind (climb.spec p leaf e path) fun a ha ↦ ?_
      refine WP.spec_mono (array_eq.spec a root) fun b hb ↦ ?_
      rw [hb, ha]
      simp only [Option.map_some, run_bind, run_pure]
      rfl
  · have hs : run (Spec.verify (bytes pk.val) (bytes m.val) (bytes sig.val)) = false := by
      rw [Spec.verify, ite_eq_left, run_pure]
      simp only [bytes_length, N, V, H, MSG_LEN, SIG]
      omega
    rw [hs]
    split
    · simp
    split
    · simp
    split
    · simp
    · refine absurd ⟨?_, ?_, ?_⟩ h <;> simp_all

end libxmss.Proofs
