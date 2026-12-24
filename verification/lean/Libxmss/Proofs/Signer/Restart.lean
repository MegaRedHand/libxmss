import Libxmss.Proofs.Signer.Calls
import Libxmss.Proofs.Signer.Made

/-! # A restart through the fast API

The owner of a key stores the seed, `b`, the nodes of the key generation and `next_leaf`. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

/-- Rust's `unwrap`. -/
def unwrap {α : Type} : Option α → Result α
  | some x => ok x
  | none => fail .panic

/-- Finishes the key generation `g` at the leaf index `next`, and makes the calls. After them it
starts again from what the owner stored: `Keygen::new` with the nodes of `g`, `finish` at the
`next_leaf` of the first signer, and more calls. Fails if a key generation gives `None`. -/
def restarted (seed : Array Std.U8 32#usize) (b : Std.U32) (g : signer.Keygen) (next : Std.U64)
    (calls calls' : List Call) :
    Result (Array Std.U8 40#usize × Array Std.U8 40#usize × List Answer × signer.Signer) := do
  let made ← signer.Keygen.finish g next
  let (pk, s) ← unwrap made
  let (out, s1) ← signerAll s calls
  let stored ← signer.Signer.next_leaf s1
  let resumed ← signer.Keygen.new seed b g.nodes
  let g' ← unwrap resumed
  let made' ← signer.Keygen.finish g' stored
  let (pk', t) ← unwrap made'
  let (out', t1) ← signerAll t calls'
  ok (pk, pk', out ++ out', t1)

/-- A restart changes nothing: the public key is the same, the specification's, and the calls before
and after it are like calls to one signer of the specification's secret key. So `sign` never signs
at a leaf index that signed before the restart. -/
theorem Keygen.restart (seed : Array Std.U8 32#usize) (b : Std.U32) (g : signer.Keygen)
    (hg : KeygenHolds g seed b) (hn : g.nodes.val.length = 2 ^ (b.val - min 10 b.val))
    (next : Std.U64) (calls calls' : List Call) (hc : ∀ c ∈ calls, c.Allowed)
    (hc' : ∀ c ∈ calls', c.Allowed) :
    restarted seed b g next calls calls' ⦃ (pk, pk', out, t) =>
      pk' = pk ∧ SignerHolds t ∧ ∃ h : b.val < Spec.H + 1,
        let key := run (Spec.keygen (bytes seed.val) ⟨b.val, h⟩)
        bytes pk.val = key.1 ∧ secretKey t.key = key.2 ∧
          History key.2 next.val t.next.val (calls ++ calls') out ∧
          Once next.val (calls ++ calls') out ⦄ := by
  have made (n : Std.U64) : ∃ pk s, signer.Keygen.finish g n = ok (some (pk, s)) := by
    obtain ⟨o, ho, h⟩ := exists_ok (Keygen.finish.spec seed b g hg n)
    rw [ite_eq_left hn] at h
    obtain ⟨pk, s, rfl, -⟩ := h
    exact ⟨pk, s, ho⟩
  obtain ⟨pk, s, hf⟩ := made next
  obtain ⟨hs, hnext, hb, hrun⟩ := Keygen.finish.holds seed b g hg next pk s hf
  obtain ⟨hpk, hsk⟩ := Prod.mk.inj hrun
  simp only [restarted, hf, bind_ok, unwrap]
  refine WP.spec_bind (signerAll.spec s hs calls hc) fun (out, s1) ⟨_, _, h1⟩ ↦ ?_
  simp only [signer.Signer.next_leaf, Keygen.resume.spec seed b g hg, bind_ok]
  obtain ⟨pk', t, hf'⟩ := made s1.next
  obtain ⟨ht, hnext', _, hrun'⟩ := Keygen.finish.holds seed b g hg s1.next pk' t hf'
  obtain ⟨hpk', hsk'⟩ := Prod.mk.inj hrun'
  refine WP.spec_bind (Pₘ := (· = some (pk', t))) (by rw [hf', WP.spec_ok]) ?_
  rintro _ rfl
  refine WP.spec_bind (Pₘ := (· = (pk', t))) ((WP.spec_ok _).2 rfl) ?_
  rintro _ rfl
  refine WP.spec_bind (signerAll.spec t ht calls' hc') fun (out', t1) ⟨h2, h3, h4⟩ ↦ ?_
  rw [hsk, hnext] at h1
  rw [hsk', hnext'] at h4
  have h := h1.append h4
  exact (WP.spec_ok _).2 ⟨(Array.eq_iff _ _).2 (bytes_injective (hpk'.trans hpk.symm)), h2, hb, hpk,
    (congrArg secretKey h3).trans hsk', h, h.once⟩

end libxmss.Proofs
