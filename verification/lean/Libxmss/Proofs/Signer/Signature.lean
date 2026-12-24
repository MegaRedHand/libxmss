import Libxmss.Proofs.Signer.Path

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

/-! # The signer's cache, and one signature

`Signer.signature.spec`: the signature is the specification's, whatever is in the cache. -/

namespace libxmss.Proofs

open SignVerify

/-- What the theorems assume of `parallel::search`: it gives the result of one thread. Only for the
arguments of `Signer::signature`: more than one thread, the engine of this computer, and all `2^32`
randomizers. -/
def ParallelSearch : Prop :=
  ∀ (n : Std.Usize) (block : Array Std.U64 17#usize) (r : lanes.Counter) («to» : Std.U64),
    1 < n.val → «to».val = 2 ^ 32 →
      parallel.search dispatch.detected n block r «to» =
        dispatch.Engine.search dispatch.detected block r 0#u64 «to»

/-- A signer whose cache, if it has one, holds the levels above the leaves it says. `Signer::new`
takes the engine of this computer, and nothing changes it. -/
structure SignerHolds (s : signer.Signer) : Prop where
  key : Valid s.key
  cache : ∀ first, s.first = some first → ∃ f,
    first.val = f * 2 ^ min 10 s.key.b.val ∧
      TreeHolds s.tree (bytes s.key.p.val) (bytes s.key.seed.val) (min 10 s.key.b.val) f
  threads : s.threads.val ≤ 1 ∨ ParallelSearch
  engine : s.engine = dispatch.detected

/-- A new signer has an empty cache and one thread. -/
theorem Signer.new.spec (k : scheme.SecretKey) (hk : Valid k) (next : Std.U64) :
    signer.Signer.new k next ⦃ s => SignerHolds s ∧ s.key = k ∧ s.next = next ⦄ := by
  simp only [signer.Signer.new, dispatch.Engine.detect, bind_ok]
  refine (WP.spec_ok _).2 ⟨⟨hk, fun first h ↦ ?_, .inl (by simp), rfl⟩, rfl, rfl⟩
  cases h

/-- `1 << b` as a `u64`. -/
theorem size.spec (b : Std.U32) (hb : b.val ≤ 32) :
    (1#u64 <<< b) ⦃ i => i.val = 2 ^ b.val ⦄ := by
  refine WP.spec_mono (U64.ShiftLeft_spec 1#u64 b (by omega)) fun i hi ↦ ?_
  have h1 : 2 ^ b.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hb
  rw [hi.1, Nat.shiftLeft_eq, show (1#u64 : Std.U64).val = 1 from rfl, Nat.one_mul,
    Nat.mod_eq_of_lt]
  scalar_tac

/-- After `fill`, the cache holds the levels above the leaves around `e`. -/
theorem Signer.fill.spec (s : signer.Signer) (hs : SignerHolds s) (e : Std.U32)
    (he : e.val < 2 ^ s.key.b.val) :
    signer.Signer.fill s e ⦃ s' => SignerHolds s' ∧ s'.key = s.key ∧ s'.next = s.next ∧
      TreeHolds s'.tree (bytes s.key.p.val) (bytes s.key.seed.val) (min 10 s.key.b.val)
        (e.val / 2 ^ min 10 s.key.b.val) ⦄ := by
  have hb := hs.key.b_le
  rw [signer.Signer.fill]
  refine WP.spec_bind (cached.spec s.key.b) fun c hc ↦ ?_
  refine WP.spec_bind (U32.ShiftRight_spec e c (by omega)) fun i hi ↦ ?_
  refine WP.spec_bind (U32.ShiftLeft_spec i c (by omega)) fun first hf ↦ ?_
  replace hf : first.val = e.val / 2 ^ c.val * 2 ^ c.val := by
    rw [hf.1, hi.1, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by scalar_tac)
  have hq : e.val / 2 ^ c.val < 2 ^ (s.key.b.val - min 10 s.key.b.val) := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [hc, ← pow_add, Nat.add_sub_cancel' (Nat.min_le_right _ _)]
    exact he
  obtain ⟨h8, h1⟩ := node_bounds hb hq
  rw [← hc] at h8 h1 ⊢
  have hfill : (do
      let a ← dispatch.Engine.subtree s.engine s.key.p s.key.seed first c s.tree
      ok { s with tree := a, first := some first }) ⦃ s' =>
        SignerHolds s' ∧ s'.key = s.key ∧ s'.next = s.next ∧
          TreeHolds s'.tree (bytes s.key.p.val) (bytes s.key.seed.val) c.val
            (e.val / 2 ^ c.val) ⦄ := by
    refine WP.spec_bind (Engine.subtree.spec s.engine _ _ first c _ (by omega) hf
      (by rw [hf]; exact h8) h1 _) fun t ht ↦ ?_
    refine (WP.spec_ok _).2 ⟨⟨hs.key, fun at' h ↦ ?_, hs.threads, hs.engine⟩, rfl, rfl, ht⟩
    obtain rfl := Option.some.inj h
    exact ⟨_, by rw [← hc]; exact hf, by rw [← hc]; exact ht⟩
  cases hfirst : s.first with
  | none => simpa using hfill
  | some at' =>
    refine WP.spec_bind (Pₘ := fun r ↦ r = (some at', decide (at' = first))) (by simp) ?_
    rintro _ rfl
    change (if decide (at' = first) = true then _ else _) ⦃ _ ⦄
    by_cases h : at' = first
    · rw [ite_eq_left (by simpa using h)]
      obtain ⟨f, h2, h3⟩ := hs.cache at' hfirst
      have hff : f = e.val / 2 ^ c.val := by
        rw [h, hf, ← hc] at h2
        exact (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h2).symm
      refine (WP.spec_ok _).2 ⟨⟨hs.key, fun x hx ↦ hs.cache x (hfirst.trans hx), hs.threads,
        hs.engine⟩, rfl, rfl, ?_⟩
      rw [← hff, hc]
      exact h3
    · rw [ite_eq_right (by simpa using h)]
      exact hfill

/-- More than one thread needs the assumption about `parallel::search`. -/
theorem Signer.with_threads.spec (s : signer.Signer) (hs : SignerHolds s) (threads : Std.Usize)
    (h : threads.val ≤ 1 ∨ ParallelSearch) :
    signer.Signer.with_threads s threads
      ⦃ s' => SignerHolds s' ∧ s'.key = s.key ∧ s'.next = s.next ⦄ :=
  (WP.spec_ok _).2 ⟨⟨hs.key, hs.cache, h, hs.engine⟩, rfl, rfl⟩

/-- `prepare` only fills the cache, at any leaf index. -/
theorem Signer.prepare.spec (s : signer.Signer) (hs : SignerHolds s) (e : Std.U32) :
    signer.Signer.prepare s e ⦃ s' => SignerHolds s' ∧ s'.key = s.key ∧ s'.next = s.next ⦄ := by
  rw [signer.Signer.prepare]
  simp only [lift, bind_ok]
  refine WP.spec_bind (size.spec s.key.b hs.key.b_le) fun i hi ↦ ?_
  have hcast : (UScalar.cast .U64 e).val = e.val := by simp
  by_cases h : UScalar.cast .U64 e < i
  · rw [ite_eq_left h]
    refine WP.spec_mono (Signer.fill.spec s hs e (by scalar_tac)) fun s' h ↦ ?_
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · rw [ite_eq_right h]
    exact (WP.spec_ok _).2 ⟨hs, rfl, rfl⟩

/-! ### One signature -/

/-- What a computation proven as a whole says about its first step. -/
theorem bind_inv {α β : Type} {x : Result α} {f : α → Result β} {P : β → Prop}
    (h : (do let a ← x; f a) ⦃ r => P r ⦄) : ∃ a, x = ok a ∧ f a ⦃ r => P r ⦄ := by
  cases x <;> simp_all

/-- Three copies, one after the other, at the start of a list. -/
theorem three_copies {α : Type} (l a b c : List α) {i j n : ℕ} (hi : a.length = i)
    (hj : i + b.length = j) (hn : j + c.length = n) (hl : n ≤ l.length) :
    (((l.setSlice! 0 a).setSlice! i b).setSlice! j c).take n = a ++ b ++ c := by
  subst hi hj hn
  have h1 := take_setSlice l a 0 (by omega)
  rw [Nat.zero_add, List.take_zero, List.nil_append] at h1
  have h2 := take_setSlice (l.setSlice! 0 a) b a.length (by rw [List.length_setSlice!]; omega)
  rw [h1] at h2
  have h3 := take_setSlice ((l.setSlice! 0 a).setSlice! a.length b) c (a.length + b.length)
    (by simp only [List.length_setSlice!]; omega)
  rwa [h2] at h3

theorem ATTEMPTS_eq : ∃ n : Std.U64, wots.ATTEMPTS = ok n ∧ n.val = Spec.ATTEMPTS := by
  refine exists_ok ?_
  unfold wots.ATTEMPTS
  refine WP.spec_mono (UScalar.ShiftLeft_IScalar_spec 1#u64 32#i32 _ (by simp) (by simp) rfl)
    fun r hr ↦ ?_
  rw [hr.1, Spec.ATTEMPTS]
  norm_num [UScalar.size, U64.size, U64.numBits, Nat.shiftLeft_eq]

/-- The signature is the specification's, whatever is in the cache. -/
theorem Signer.signature.spec (s : signer.Signer) (hs : SignerHolds s) (e : Std.U32)
    (he : e.val < 2 ^ s.key.b.val) (m : Array Std.U8 40#usize) :
    signer.Signer.signature s e m ⦃ (o, s') =>
      SignerHolds s' ∧ s'.key = s.key ∧ s'.next = s.next ∧
        o.map (fun x ↦ bytes x.val) =
          run (Spec.sign (secretKey s.key) e.val (bytes m.val)) ⦄ := by
  have hm : (bytes m.val).length = MSG_LEN := by rw [bytes_length]; simp [MSG_LEN]
  obtain ⟨A, hA, hA'⟩ := ATTEMPTS_eq
  have hA32 : A.val = 2 ^ 32 := by rw [hA', Spec.ATTEMPTS]
  rw [signer.Signer.signature]
  refine WP.spec_bind (Signer.fill.spec s hs e he) fun s1 ⟨hs1, hkey, hnext, htree⟩ ↦ ?_
  have hspec : ¬((bytes m.val).length ≠ MSG_LEN ∨ 2 ^ (secretKey s1.key).b ≤ e.val) := by
    rintro (h | h)
    · exact h hm
    · exact absurd he (Nat.not_lt.2 (hkey ▸ h))
  rw [← hkey] at he htree ⊢
  rw [Spec.sign, ite_eq_right hspec]
  simp only [lift, bind_ok]
  refine WP.spec_bind Sponge.new.spec fun s0 h0 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h0) fun p1 h1 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h1) fun p2 h2 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h2) fun p3 h3 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h3) fun p4 h4 ↦ ?_
  refine WP.spec_bind (Sponge.absorb.spec _ _ _ h4) fun p5 h5 ↦ ?_
  rw [Array.val_to_slice, Array.val_to_slice, Array.val_to_slice, Array.val_to_slice,
    Array.val_to_slice, FRAME_spec, to_be_bytes.spec, List.nil_append] at h5
  refine WP.spec_bind (Sponge.keccak256.spec 20#usize _ _ h5 (by simp)) fun first hfirst ↦ ?_
  -- The search.
  obtain ⟨block, hblock, hs2⟩ := bind_inv (Engine.search.spec s1.engine s1.key.p s1.key.root e m
    first 0#u64 A (by simp) (by omega))
  obtain ⟨counter, hcounter, hs3⟩ := bind_inv hs2
  have hsearch : (if s1.threads ≤ 1#usize then do
        let i ← wots.ATTEMPTS
        dispatch.Engine.search s1.engine block counter 0#u64 i
      else do
        let i ← wots.ATTEMPTS
        parallel.search s1.engine s1.threads block counter i) =
      dispatch.Engine.search s1.engine block counter 0#u64 A := by
    rw [hA, bind_ok, bind_ok]
    by_cases ht : s1.threads ≤ 1#usize
    · rw [ite_eq_left ht]
    · rw [ite_eq_right ht]
      rw [hs1.engine]
      exact hs1.threads.resolve_left (by scalar_tac) _ _ _ _ (by scalar_tac) hA32
  rw [hblock, bind_ok, hcounter, bind_ok, hsearch]
  refine WP.spec_bind hs3 fun c ⟨_, hc, hnone, hsome⟩ ↦ ?_
  rw [hA, bind_ok]
  have hrand := randomizer_eq (bytes s1.key.p.val) (bytes s1.key.root.val) e.val (bytes m.val)
    (Spec.toNat (bytes first.val)) Spec.ATTEMPTS c.val (fun i hi ↦ hnone i (by simp) hi) (hA' ▸ hc)
  rw [run_bind, run_bind]
  rw [hfirst] at hrand hsome
  have hrand' : run (Spec.randomizer (secretKey s1.key).P (secretKey s1.key).root e.val
    (bytes m.val) (Spec.toNat ((run (Spec.keccak256 ((secretKey s1.key).prf ++
      (secretKey s1.key).P ++ Spec.FRAME ++ bytes m.val ++ Spec.be 4 e.val))).take N))
      Spec.ATTEMPTS 0) = _ := hrand
  rw [hrand']
  clear hrand hrand'
  by_cases hcA : c = A
  · rw [ite_eq_left hcA, ite_eq_left (by rw [hcA, hA'])]
    refine (WP.spec_ok _).2 ⟨hs1, rfl, hnext, ?_⟩
    simp
  have hne : ¬ c.val = Spec.ATTEMPTS := fun h ↦ hcA (UScalar.eq_of_val_eq (h.trans hA'.symm))
  rw [ite_eq_right hcA, ite_eq_right hne, ite_eq_left (hsome (by omega))]
  -- The randomizer found.
  have hplus := Counter.plus.spec first c
  rw [hcounter, bind_ok, hfirst] at hplus
  refine WP.spec_bind hplus fun w hw ↦ ?_
  refine WP.spec_bind (hash_of.spec w _ hw) fun r hr ↦ ?_
  refine WP.spec_bind (Wots.digits.spec s1.key.p s1.key.root e m r) fun x ⟨hx, hx4⟩ ↦ ?_
  rw [hr] at hx
  have hx3 : ∀ i < 80, x.val[i]!.val ≤ 3 := by
    intro i hi
    have hl : i < x.val.length := by simpa using hi
    rw [getElem!_pos x.val i hl]
    exact Nat.le_of_lt_succ (hx4 _ (List.mem_map.2 ⟨_, List.getElem_mem hl, rfl⟩))
  -- The parts, one after the other.
  simp only [VALUES_LEN_eq, N_eq, bind_ok,
    usize_add (a := 4#usize) (b := 20#usize) (c := 24#usize) (by simp),
    usize_add (a := 24#usize) (b := 1600#usize) (c := 1624#usize) (by simp)]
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
  refine WP.spec_bind (Engine.open.spec s1.engine s1.key.p s1.key.seed e x hx3) fun values hv ↦ ?_
  refine WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _
    (by rw [hl3, Array.length_to_slice]; simp)) fun c3 hc3 ↦ ?_
  subst hc3
  refine WP.spec_bind (write_path.spec s1.key hs1.key e he s1.tree htree _) fun out hout ↦ ?_
  refine (WP.spec_ok _).2 ⟨hs1, rfl, hnext, ?_⟩
  have h3 := three_copies (Array.repeat 2264#usize 0#u8).val (core.num.U32.to_be_bytes e).val
    r.val values.val (i := 4) (j := 24) (n := 1624) (by simp) (by simp) (by simp)
    (by rw [(Array.repeat 2264#usize 0#u8).property]; decide)
  rw [hb3, hb2, hb1] at hout
  simp only [Array.val_to_slice] at hout
  rw [Option.map_some, hout]
  refine (congrArg (fun l ↦ some (bytes l ++ _)) h3).trans ?_
  rw [bytes_append, bytes_append, to_be_bytes.spec, hv, hr, hx]
  simp only [run_bind, run_pure]
  rfl

end libxmss.Proofs
