import Libxmss.Proofs.Lanes.Chains
import Libxmss.Proofs.Lanes.Verify.Chains
import Libxmss.Proofs.Lanes.Verify.Climb
import Libxmss.Proofs.Lanes.Verify.Leaves
import Libxmss.Proofs.Tree

/-! # The engine's verifier is the specification's -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- `Claim::new` gives a claim exactly for the right lengths. The specification's verifier rejects
any others too. -/
theorem Claim.new.spec (pk m sig : Slice Std.U8) :
    lanes.Claim.new pk m sig ⦃ o =>
      (o.isSome ↔ pk.length = 40 ∧ m.length = 40 ∧ sig.length = 2264) ∧
        (o = none → run (Spec.verify (bytes pk.val) (bytes m.val) (bytes sig.val)) = false) ⦄ := by
  refine WP.spec_mono (Claim.new.full pk m sig) fun o ⟨h1, h2⟩ ↦ ⟨?_, fun h ↦ (h1 h).2⟩
  cases o with
  | none => exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h (h1 rfl).1⟩
  | some c =>
    have h := h2 c rfl
    exact ⟨fun _ ↦ ⟨by simpa using h.pk_length, by simpa using h.m_length,
      by simpa using h.sig_length⟩, fun _ ↦ rfl⟩

/-- The end of chain `i` of a signature whose digest is `d`. -/
def sigEnd (pk sig d : Bytes) (i : ℕ) : Bytes :=
  run (Spec.chain (pk.take 20) (Spec.toNat (sig.take 4)) i (Wots.chunk (sig.drop 24) i)
    (Wots.digit d i) 3)

/-- The root that a signature with the digest `d` leads to. -/
def sigRoot (pk sig d : Bytes) : Bytes :=
  (List.range' 0 32).foldl (climbStep (pk.take 20) (sig.drop 1624) (Spec.toNat (sig.take 4)))
    (run (Spec.th (pk.take 20) (Spec.adrs Spec.WOTS_PK (Spec.toNat (sig.take 4)))
      ((List.range 80).map (sigEnd pk sig d)).flatten))

/-- The specification's verdict, for the right lengths. -/
theorem run_verify (pk m sig d : Bytes) (h1 : pk.length = 40) (h2 : m.length = 40)
    (h3 : sig.length = 2264) (hd : d = digestOf (pk.take 20) (pk.drop 20)
      (Spec.toNat (sig.take 4)) m ((sig.drop 4).take 20)) :
    run (Spec.verify pk m sig) =
      if digitSum d = 160 then sigRoot pk sig d == pk.drop 20 else false := by
  have hl : ¬(pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG) := by
    simp only [h1, h2, h3, N, MSG_LEN, SIG, V, H]; decide
  have hN : Spec.N = 20 := rfl
  have hVN : Spec.V * 20 = 1600 := rfl
  rw [Spec.verify, ite_eq_right hl]
  simp only [run_bind, Spec.wotsPkFromSig, hN, hVN, digits_eq, ← hd]
  by_cases hs : digitSum d = 160
  · have hs' : ¬ ((List.range 80).map (Wots.digit d)).sum ≠ Spec.T := not_not.2 hs
    rw [ite_eq_right hs', ite_eq_left hs]
    have hc : Spec.chunks ((sig.drop 24).take 1600) 20 =
        (List.range 80).map (Wots.chunk (sig.drop 24)) := by
      refine (Wots.chunks_eq 80 ((sig.drop 24).take 1600) (by simp [h3])).trans ?_
      refine List.map_congr_left fun i hi ↦ ?_
      have hi := List.mem_range.1 hi
      rw [Wots.chunk, Wots.chunk, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    have he : ((List.range 80).map (Wots.chunk (sig.drop 24))).zipIdx.map (fun x ↦
        run (Spec.chain (pk.take 20) (Spec.toNat (sig.take 4)) x.2 x.1
          (((List.range 80).map (Wots.digit d)).getD x.2 0) (Spec.W - 1))) =
        (List.range 80).map (sigEnd pk sig d) := by
      rw [Wots.zipIdx_map_range, List.map_map]
      refine List.map_congr_left fun i hi ↦ ?_
      have hi := List.mem_range.1 hi
      simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some]
      rfl
    simp only [run_bind, run_map, run_mapM, show 4 + 20 = 24 from rfl,
      show 24 + 1600 = 1624 from rfl, hc, he, run_climb _ (sig.drop 1624) _ _ (by simp [h3]),
      run_pure]
    rfl
  · have hs' : ((List.range 80).map (Wots.digit d)).sum ≠ Spec.T := hs
    rw [ite_eq_left hs', ite_eq_right hs]
    simp

include K in
theorem roots_loop.spec (n : ℕ) (v : Array S 3#usize)
    (out : Array (Array Std.U64 3#usize) 8#usize) (k : Std.Usize) (hn : k.val + n = K.width)
    (ho : ∀ l < k.val, ∀ g, K.Holds v l g → Holds out.val[l]! g) :
    lanes.roots_loop L v out k ⦃ r => ∀ l < K.width, ∀ g, K.Holds v l g → Holds r.val[l]! g ⦄ := by
  have h8 := K.width_le
  induction n generalizing out k with
  | zero =>
    rw [lanes.roots_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    rwa [show k.val = K.width by omega] at ho
  | succ n ih =>
    rw [lanes.roots_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (lane_any.spec K v k (by omega)) fun a ha ↦ ?_
    refine WP.spec_bind (update.spec out k a (by simp; omega)) fun out1 ho1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    exact ih out1 k1 (by omega)
      (fill (f := fun l a ↦ ∀ g, K.Holds v l g → Holds a g) ho1 hk1 ha ho)

include K in
/-- The root of each claim, on any kernel that has a lane for it. -/
theorem roots.spec (claims : Slice lanes.Claim) (h0 : 0 < claims.length) (c : lanes.Chains)
    (count : Std.Usize) (hc : count.val = claims.length) (h : claims.length ≤ K.width) :
    lanes.roots L claims c count ⦃ r => ∀ k < claims.length, ∀ (P path : Bytes) (f : ℕ → Bytes),
      Holds (claims.val[k]!).key.p P →
      (∀ z < 32, Holds (claims.val[k]!).path.val[z]! (Wots.chunk path z)) →
      (∀ i < 80, Holds c.values.val[80 * k + i]! (f i)) →
      Holds r.val[k]! ((List.range' 0 32).foldl (climbStep P path (claims.val[k]!).key.e.val)
        (run (Spec.th P (Spec.adrs Spec.WOTS_PK (claims.val[k]!).key.e.val)
          ((List.range 80).map f).flatten))) ⦄ := by
  have h8 := K.width_le
  rw [lanes.roots]
  refine WP.spec_bind (load_keys.spec K claims h0) ?_
  rintro ⟨p, e⟩ hpe
  refine WP.spec_bind (leaves_of_ends.spec K p e c count (by omega)) fun a ha ↦ ?_
  refine WP.spec_bind (lanes_climb_loop.spec K 32 p claims h0 a 0#u32 (by simp)) fun v hv ↦ ?_
  refine WP.spec_mono (roots_loop.spec K K.width v _ 0#usize (by simp) fun l hl ↦ by simp at hl)
    fun r hr k hk P path f hP hpath hf ↦ ?_
  have hw : k < K.width := by omega
  obtain ⟨p1, p2⟩ := hpe k hw hk
  exact hr k hw _ (hv k hw hk _ _ _ (p1 _ hP) hpath
    (ha k hw (by omega) _ _ f (by scalar_tac) (p1 _ hP) p2 hf))

include K in
/-- The engine's verdict on each claim is the specification's. -/
theorem lanes_verify.spec {T : Type} [Inhabited T] {M : kernels.Lane T} (K1 : Lawful M)
    (claims : Slice lanes.Claim) (h0 : 0 < claims.length)
    (h : claims.length ≤ K.width) :
    lanes.verify L M claims ⦃ r => ∀ k (hk : k < claims.length), ∀ pk m sig : Slice Std.U8,
      lanes.Claim.new pk m sig = ok (some claims.val[k]) →
      r.val[k]! = run (Spec.verify (bytes pk.val) (bytes m.val) (bytes sig.val)) ⦄ := by
  have h8 := K.width_le
  have hc : claims.len.val = claims.length := by simp
  rw [lanes.verify]
  refine WP.spec_bind (digests.spec K claims h0) fun digest hd ↦ ?_
  choose! d hd1 hd2 using hd
  refine WP.spec_bind (slice_index.spec claims 0#usize (by simpa using h0)) fun c0 _ ↦ ?_
  refine WP.spec_bind (verify_loop0.spec K claims.length claims claims.len hc h digest d
    (fun k hk ↦ hd1 k (by omega)) _ _ _ 0#usize (by simp) (fun l hl ↦ by simp at hl)
    fun l _ hl ↦ repeat_get _ _ _ (by simpa using hl)) ?_
  rintro ⟨keys, valid, c⟩ ⟨hto, hr⟩
  have hto : c.«to» = Array.repeat 640#usize 3#u8 := hto
  have h3 : ∀ i < 640, c.«to».val[i]! = 3#u8 := fun i hi ↦ by
    rw [hto, repeat_get _ _ _ (by simpa using hi)]
  refine WP.spec_bind (advance.spec K keys c claims.len (by omega) fun i hi ↦ by
    rw [h3 i hi]; simp) fun c2 hc2 ↦ ?_
  refine WP.spec_bind (Pₘ := fun roots ↦ ∀ k < claims.length, ∀ (P path : Bytes) (f : ℕ → Bytes),
      Holds (claims.val[k]!).key.p P →
      (∀ z < 32, Holds (claims.val[k]!).path.val[z]! (Wots.chunk path z)) →
      (∀ i < 80, Holds c2.values.val[80 * k + i]! (f i)) →
      Holds roots.val[k]! ((List.range' 0 32).foldl (climbStep P path (claims.val[k]!).key.e.val)
        (run (Spec.th P (Spec.adrs Spec.WOTS_PK (claims.val[k]!).key.e.val)
          ((List.range 80).map f).flatten)))) ?_ fun roots hroots ↦ ?_
  · by_cases h1 : claims.len = 1#usize
    · rw [ite_eq_left h1]
      have := Nat.pos_of_dvd_of_pos K1.width_dvd (by decide)
      exact roots.spec K1 claims h0 c2 claims.len hc (by scalar_tac)
    · rw [ite_eq_right h1]
      exact roots.spec K claims h0 c2 claims.len hc h
  refine WP.spec_mono (verify_loop1.spec claims.length claims claims.len hc (by omega) valid roots valid
    0#usize (by simp) (fun l hl ↦ by simp at hl) fun _ _ ↦ rfl) fun r hans k hk pk m sig hnew ↦ ?_
  have hcl : Claims claims.val[k]! (bytes pk.val) (bytes m.val) (bytes sig.val) := by
    have := Claim.new.full pk m sig
    rw [hnew, WP.spec_ok] at this
    rw [getElem!_pos claims.val k hk]
    exact this.2 _ rfl
  have hw : k < K.width := by omega
  have hready := hr k hk
  obtain ⟨n1, n2⟩ := hans k hk
  rw [run_verify _ _ _ (d k) hcl.pk_length hcl.m_length hcl.sig_length
    (hd2 k hw hk _ _ _ hcl)]
  by_cases hs : digitSum (d k) = 160
  · rw [ite_eq_left hs]
    refine n2 (by rw [hready.valid, decide_eq_true hs]) _ _ ?_ hcl.root
    have := hroots k hk _ _ (sigEnd (bytes pk.val) (bytes sig.val) (d k)) hcl.p hcl.path
      fun i hi ↦ ?_
    · rw [hcl.e] at this
      exact this
    · obtain ⟨q1, q2⟩ := hready.chains hs i hi
      have := hc2 k (by omega) i hi _ _ (by rw [hready.key]; exact hcl.p)
        (by rw [q1]; exact hcl.values i hi)
      rw [hready.key, q2, h3 _ (by omega), hcl.e] at this
      exact this
  · rw [ite_eq_right hs]
    exact n1 (by rw [hready.valid, decide_eq_false hs])

end libxmss.Proofs
