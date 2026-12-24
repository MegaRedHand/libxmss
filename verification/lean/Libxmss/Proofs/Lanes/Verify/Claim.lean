import Libxmss.Proofs.Lanes.Chains.Group
import Libxmss.Proofs.Lanes.Digest
import Libxmss.Proofs.Verify

/-! # A claim holds the words of the public key, the message and the signature -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

open SignVerify

instance : Inhabited lanes.Claim :=
  ⟨⟨default, Array.repeat 3#usize 0#u64, Array.repeat 17#usize 0#u64, Array.repeat 3#usize 0#u64,
    Array.repeat 80#usize (Array.repeat 3#usize 0#u64),
    Array.repeat 32#usize (Array.repeat 3#usize 0#u64)⟩⟩

/-- `words_from` reads one hash value after the other. -/
theorem words_from_loop.spec (n : ℕ) (L : Std.Usize) (x : Slice Std.U8) (pos : Std.Usize)
    (h : pos.val + 20 * L.val ≤ x.length) (out : Array (Array Std.U64 3#usize) L) (i : Std.Usize)
    (hn : i.val + n = L.val)
    (ho : ∀ k < i.val, Holds out.val[k]! (Wots.chunk ((bytes x.val).drop pos.val) k)) :
    lanes.words_from_loop x pos out i ⦃ r =>
      ∀ k < L.val, Holds r.val[k]! (Wots.chunk ((bytes x.val).drop pos.val) k) ⦄ := by
  have hm : x.val.length ≤ Usize.max := x.property
  have h : pos.val + 20 * L.val ≤ x.val.length := h
  induction n generalizing out i with
  | zero =>
    rw [lanes.words_from_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact fun k hk ↦ ho k (by omega)
  | succ n ih =>
    have hN : hash.N.val = 20 := by simp [hash.N]
    rw [lanes.words_from_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (Usize.mul_spec (by rw [hN]; omega)) fun i1 hi1 ↦ ?_
    rw [hN] at hi1
    refine WP.spec_bind (Usize.add_spec (by omega)) fun i2 hi2 ↦ ?_
    refine WP.spec_bind (hash_at.spec x i2 (by change _ ≤ x.val.length; omega)) fun a ha ↦ ?_
    refine WP.spec_bind (words_of.spec a) fun a1 ha1 ↦ ?_
    refine WP.spec_bind (update.spec out i a1 (by omega)) fun a2 ha2 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i3 hi3 ↦ ?_
    have hi3 : i3.val = i.val + 1 := by simpa using hi3
    refine ih a2 i3 (by omega) fun k hk ↦ ?_
    rw [ha2]
    by_cases hki : k = i.val
    · rw [ite_eq_left hki, hki]
      have e : bytes a.val = Wots.chunk ((bytes x.val).drop pos.val) i.val := by
        rw [ha, hi2, hi1, Wots.chunk, List.drop_drop, Nat.mul_comm 20]
        simp [bytes, List.map_take, List.map_drop]
      rwa [← e]
    · rw [ite_eq_right hki]
      exact ho k (by omega)

theorem words_from.spec (L : Std.Usize) (x : Slice Std.U8) (pos : Std.Usize)
    (h : pos.val + 20 * L.val ≤ x.length) :
    lanes.words_from L x pos ⦃ r =>
      ∀ k < L.val, Holds r.val[k]! (Wots.chunk ((bytes x.val).drop pos.val) k) ⦄ := by
  rw [lanes.words_from]
  exact words_from_loop.spec L.val L x pos h _ 0#usize (by simp) fun k hk ↦ by simp at hk

/-- What `Claim::new` puts in the claim that `sig` signs `m` under `pk`. -/
structure Claims (c : lanes.Claim) (pk m sig : Bytes) : Prop where
  pk_length : pk.length = 40
  m_length : m.length = 40
  sig_length : sig.length = 2264
  p : Holds c.key.p (pk.take 20)
  root : Holds c.root (pk.drop 20)
  e : c.key.e.val = Spec.toNat (sig.take 4)
  block : BlockHolds (fun i ↦ word c.block.val[i]!) (pk.take 20) (pk.drop 20) c.key.e.val m
  randomizer : Holds c.randomizer ((sig.drop 4).take 20)
  values : ∀ i < 80, Holds c.values.val[i]! (Wots.chunk (sig.drop 24) i)
  path : ∀ i < 32, Holds c.path.val[i]! (Wots.chunk (sig.drop 1624) i)

/-- `Claim::new` refuses the wrong lengths, and otherwise reads the claim. -/
theorem Claim.new.full (pk m sig : Slice Std.U8) :
    lanes.Claim.new pk m sig ⦃ o =>
      (o = none → ¬ (pk.val.length = 40 ∧ m.val.length = 40 ∧ sig.val.length = 2264) ∧
        run (Spec.verify (bytes pk.val) (bytes m.val) (bytes sig.val)) = false) ∧
        ∀ c, o = some c → Claims c (bytes pk.val) (bytes m.val) (bytes sig.val) ⦄ := by
  have hM : hash.MESSAGE_LEN = 40#usize := by unfold hash.MESSAGE_LEN; rfl
  rw [lanes.Claim.new]
  simp only [PUBLIC_KEY_LEN_eq, SIGNATURE_LEN_eq, VALUES_LEN_eq, N_eq, hM, bind_ok,
    usize_add (a := 4#usize) (b := 20#usize) (c := 24#usize) (by simp),
    usize_add (a := 24#usize) (b := 1600#usize) (c := 1624#usize) (by simp),
    lift, Array.to_slice_mut]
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
    refine WP.spec_bind (Slice.index_usize_spec sig 0#usize (by simp [h3])) fun b0 hb0 ↦ ?_
    refine WP.spec_bind (Slice.index_usize_spec sig 1#usize (by simp [h3])) fun b1 hb1 ↦ ?_
    refine WP.spec_bind (Slice.index_usize_spec sig 2#usize (by simp [h3])) fun b2 hb2 ↦ ?_
    refine WP.spec_bind (Slice.index_usize_spec sig 3#usize (by simp [h3])) fun b3 hb3 ↦ ?_
    have he := from_be_bytes.spec (Array.make 4#usize [b0, b1, b2, b3])
    generalize core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3]) = e at he ⊢
    subst hs1
    have hm := from_slice_bytes (Array.repeat 40#usize 0#u8) s1 h2
    generalize (Array.repeat 40#usize 0#u8).from_slice s1 = m' at hm ⊢
    refine WP.spec_bind (words_of.spec p) fun w1 hw1 ↦ ?_
    refine WP.spec_bind (words_of.spec root) fun w2 hw2 ↦ ?_
    refine WP.spec_bind (digest_block.spec p root m' e) fun b hb ↦ ?_
    refine WP.spec_bind (hash_at.spec sig 4#usize (by simp [h3])) fun r hr ↦ ?_
    refine WP.spec_bind (words_of.spec r) fun w3 hw3 ↦ ?_
    refine WP.spec_bind (words_from.spec 80#usize sig 24#usize (by simp [h3])) fun v hv ↦ ?_
    refine WP.spec_bind (words_from.spec 32#usize sig 1624#usize (by simp [h3])) fun a ha ↦ ?_
    rw [WP.spec_ok]
    refine ⟨fun h ↦ by simp at h, ?_⟩
    rintro c ⟨⟩
    have take (n : ℕ) (l : List Std.U8) : (bytes l).take n = bytes (l.take n) := by simp [bytes]
    have drop (n : ℕ) (l : List Std.U8) : (bytes l).drop n = bytes (l.drop n) := by simp [bytes]
    have hp' : bytes p.val = (bytes pk.val).take 20 := by rw [take, hp]; rfl
    have hroot' : bytes root.val = (bytes pk.val).drop 20 := by
      rw [drop, hroot, List.take_of_length_le (by simp [h1])]; rfl
    refine ⟨by simp [h1], by simp [h2], by simp [h3], hp' ▸ hw1, hroot' ▸ hw2, ?_,
      by rw [← hp', ← hroot', ← hm]; exact hb, ?_, hv, ha⟩
    · rw [he, take]
      congr 2
      refine List.ext_getElem (by simp [h3]) fun i i1 i2 ↦ ?_
      have hi : i < 4 := by simpa using i1
      interval_cases i <;> simp [*]
    · have : bytes r.val = ((bytes sig.val).drop 4).take 20 := by rw [drop, take, hr]; rfl
      rwa [← this]
  · have hs : run (Spec.verify (bytes pk.val) (bytes m.val) (bytes sig.val)) = false := by
      rw [Spec.verify, ite_eq_left, run_pure]
      simp only [bytes_length, N, V, H, MSG_LEN, SIG]
      omega
    have hn : (ok none : Result (Option lanes.Claim)) ⦃ o =>
        (o = none → ¬ (pk.val.length = 40 ∧ m.val.length = 40 ∧ sig.val.length = 2264) ∧
        run (Spec.verify (bytes pk.val) (bytes m.val) (bytes sig.val)) = false) ∧
        ∀ c, o = some c → Claims c (bytes pk.val) (bytes m.val) (bytes sig.val) ⦄ := by
      rw [WP.spec_ok]
      exact ⟨fun _ ↦ ⟨h, hs⟩, fun c h ↦ by simp at h⟩
    split
    · exact hn
    split
    · exact hn
    split
    · exact hn
    · refine absurd ⟨?_, ?_, ?_⟩ h <;> simp_all

end libxmss.Proofs
