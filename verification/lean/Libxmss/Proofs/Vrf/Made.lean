import Libxmss.Proofs.Vrf.Cache

/-! # leanVRF: from a seed to verified proofs

Key generation in any steps, then any sequence of calls to the key that it makes. -/

open Aeneas Aeneas.Std Result
open leanXMSS libxmss.Proofs.Hash
open LeanVrf hiding Bytes

namespace libxmss.Proofs.Vrf

/-- A step of key generation: `advance`, and perhaps a restart from the nodes made so far. -/
structure Step where
  count : Std.Usize
  threads : Std.Usize
  restart : Bool

/-- The steps, one after the other. -/
def steps (seed : Array Std.U8 32#usize) (first last : Std.U32) :
    List Step → vrf.Keygen → Result (Option vrf.Keygen)
  | [], g => ok (some g)
  | s :: rest, g => do
    let g ← g.advance s.count s.threads
    if s.restart then
      let o ← vrf.Keygen.new seed first last g.nodes
      match o with
      | none => ok none
      | some g => steps seed first last rest g
    else steps seed first last rest g

theorem steps.spec (seed : Array Std.U8 32#usize) (first last : Std.U32) (l : List Step)
    (hl : ∀ s ∈ l, s.threads.val ≤ 1 ∨ ParallelNodes) (g : vrf.Keygen)
    (hg : KeygenHolds g seed first last) :
    ∃ g', steps seed first last l g = ok (some g') ∧ KeygenHolds g' seed first last ∧
      g'.height = g.height ∧ g'.nodes.val.length =
        min (g.nodes.val.length + (l.map fun s ↦ s.count.val).sum) (count g.tree g.height.val) := by
  induction l generalizing g with
  | nil => exact ⟨g, rfl, hg, rfl, by simpa using hg.length⟩
  | cons s l ih =>
    obtain ⟨g1, h1, hg1, hh1, hn1⟩ := exists_ok (Keygen.advance.spec seed first last g hg s.count
      s.threads (hl s (by simp)))
    obtain ⟨g', h', hg', hh', hn'⟩ := ih (fun x hx ↦ hl x (by simp [hx])) g1 hg1
    refine ⟨g', ?_, hg', hh'.trans hh1, ?_⟩
    · rw [steps, h1, bind_ok]
      cases s.restart
      · simpa using h'
      · simpa [Keygen.resume.spec seed first last g1 hg1] using h'
    · rw [hn', hn1, hh1, hg1.tree, hg.tree, List.map_cons, List.sum_cons]
      omega

/-- From every seed and range, any steps that make enough nodes give the key, on any numbers of threads
and with a restart after any step. -/
theorem Keygen.makes_key (seed : Array Std.U8 32#usize) (first last : Std.U32)
    (h : first.val ≤ last.val) (l : List Step)
    (hl : ∀ s ∈ l, s.threads.val ≤ 1 ∨ ParallelNodes)
    (enough : ∀ z, vrf.Tree.kept ⟨seed, first, last⟩ = ok z →
      count ⟨seed, first, last⟩ z.val ≤ (l.map fun s ↦ s.count.val).sum) :
    ∃ g g' k, vrf.Keygen.new seed first last (alloc.vec.Vec.new _) = ok (some g) ∧
      steps seed first last l g = ok (some g') ∧ g'.finish = ok (some k) ∧
      KeyHolds k seed first last := by
  obtain ⟨g, h0, hg, hn⟩ := Keygen.start.spec seed first last h
  obtain ⟨g', h1, hg', hh, hn'⟩ := steps.spec seed first last l hl g hg
  have hc := enough g.height (by rw [← hg.tree]; exact hg.height)
  rw [← hg.tree] at hc
  obtain ⟨o, h2, h3⟩ := exists_ok (Keygen.finish.spec seed first last g' hg')
  rw [ite_eq_left (by rw [hn', hh, hg'.tree, ← hg.tree]; omega)] at h3
  obtain ⟨k, rfl, hk⟩ := h3
  exact ⟨g, g', k, h0, h1, h2, hk⟩

/-- A call to a key. `reload` writes the cache, and reads it with the root of the key. -/
inductive Call where
  | prove (slot : Std.U32)
  | prepare (slot : Std.U32)
  | reload

/-- The calls, one after the other: the proofs that they give. A reload that fails has no answer. -/
def keyAll (seed : Array Std.U8 32#usize) :
    vrf.Key → List Call → Result (Option (List (Option (Array Std.U8 1320#usize))))
  | _, [] => ok (some [])
  | k, .prove slot :: rest => do
    let (p, k) ← k.prove slot
    let out ← keyAll seed k rest
    ok (out.map (p :: ·))
  | k, .prepare slot :: rest => do
    let k ← k.prepare slot
    keyAll seed k rest
  | k, .reload :: rest => do
    let root ← k.root
    let b ← k.to_bytes
    let o ← vrf.Key.from_bytes seed root (alloc.vec.Vec.deref b)
    match o with
    | none => ok none
    | some k => keyAll seed k rest

/-- The slots asked for. -/
def Call.slot : Call → Option Std.U32
  | .prove slot => some slot
  | _ => none

/-- Reading the cache of a key gives that key. -/
theorem Key.reload.spec {k : vrf.Key} {seed : Array Std.U8 32#usize} {first last : Std.U32}
    (h : KeyHolds k seed first last) :
    ∃ root b k', k.root = ok root ∧ k.to_bytes = ok b ∧
      vrf.Key.from_bytes seed root (alloc.vec.Vec.deref b) = ok (some k') ∧
      KeyHolds k' seed first last := by
  obtain ⟨root, hr, hroot⟩ := exists_ok (Key.root_spec h)
  obtain ⟨b, hb, hbytes⟩ := exists_ok (Key.to_bytes.spec h)
  obtain ⟨o, ho, -, h2⟩ := exists_ok (Key.from_bytes.spec seed root (alloc.vec.Vec.deref b))
  obtain ⟨k', rfl, hk'⟩ := h2 k first last h (by rw [deref_val]; exact hbytes) hroot
  exact ⟨root, b, k', hr, hb, ho, hk'⟩

/-- Whatever was asked before, whatever is cached and however often the key was written and read again,
each proof is the specification's, and there is none exactly for the slots outside of the range. -/
theorem keyAll.spec {k : vrf.Key} {seed : Array Std.U8 32#usize} {first last : Std.U32}
    (h : KeyHolds k seed first last) (calls : List Call) :
    keyAll seed k calls ⦃ o => o.map (List.map (Option.map fun p ↦ bytes p.val)) =
      some ((calls.filterMap Call.slot).map fun slot ↦
        if first.val ≤ slot.val ∧ slot.val ≤ last.val then
          some (proveBytes (bytes seed.val) first.val last.val slot.val) else none) ⦄ := by
  induction calls generalizing k with
  | nil => simp [keyAll]
  | cons c calls ih =>
    cases c with
    | prove slot =>
      rw [keyAll]
      refine WP.spec_bind (Key.prove.spec h slot) fun (p, k') ⟨hk', hp⟩ ↦ ?_
      refine WP.spec_bind (ih hk') fun o ho ↦ (WP.spec_ok _).2 ?_
      cases o with
      | none => simp at ho
      | some out =>
        rw [Option.map_some, Option.some.injEq] at ho
        rw [Option.map_some, Option.map_some, Option.some.injEq, List.map_cons, ho,
          show (Call.prove slot :: calls).filterMap Call.slot = slot :: calls.filterMap Call.slot from rfl,
          List.map_cons]
        congr 1
        split_ifs at hp ⊢ with hin
        · obtain ⟨q, rfl, hq⟩ := hp
          rw [Option.map_some, hq]
        · subst hp; rfl
    | prepare slot =>
      rw [keyAll]
      refine WP.spec_bind (Key.prepare_spec h slot) fun k' hk' ↦ ?_
      exact ih hk'
    | reload =>
      obtain ⟨root, b, k', h1, h2, h3, h4⟩ := Key.reload.spec h
      rw [keyAll, h1, bind_ok, h2, bind_ok, h3, bind_ok]
      exact ih h4

/-- `verify` accepts every proof that a key gives, with the root of that key. -/
theorem Key.prove.verifies {k k' : vrf.Key} {seed : Array Std.U8 32#usize} {first last : Std.U32}
    (h : KeyHolds k seed first last) (slot : Std.U32) (p : Array Std.U8 1320#usize) (root : Value)
    (hr : k.root = ok root) (hp : k.prove slot = ok (some p, k')) :
    vrf.verify (Array.to_slice root) (UScalar.cast .U64 slot) (Array.to_slice p) = ok true := by
  have h1 := Key.root_spec h
  rw [hr, WP.spec_ok] at h1
  have h2 := Key.prove.spec h slot
  rw [hp, WP.spec_ok] at h2
  obtain ⟨-, h2⟩ := h2
  split_ifs at h2 with hin
  obtain ⟨q, hq, h2⟩ := h2
  obtain rfl := Option.some.inj hq
  obtain ⟨r, h3, rfl⟩ := exists_ok (verify.spec (Array.to_slice root) (UScalar.cast .U64 slot)
    (Array.to_slice p))
  have hw : (word (UScalar.cast .U64 slot)).toNat = slot.val := cast64 slot
  have h32 : last.val < 2 ^ 32 := by clear * -; scalar_tac
  rw [h3, to_slice_val, to_slice_val, h1, h2, ← hw]
  exact congrArg ok (verify_prove_correct _ _ _ _ (by rw [hw]; exact hin.1) (by rw [hw]; exact hin.2) h32)

end libxmss.Proofs.Vrf
