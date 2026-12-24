import Libxmss.Proofs.Signer.Sign

/-! # Any calls to a signer, in any order

`signerAll` makes a list of calls. Every signature is the specification's (`signerAll.spec`), `sign`
never signs at a leaf index that signed before (`signerAll.once`), also after a restart
(`signerAll.restart`), and a signature depends on nothing but the key, the leaf index and the
message (`signerAll.deterministic`). -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

/-- A call to a signer. -/
inductive Call where
  | prepare (e : Std.U32)
  | withThreads (n : Std.Usize)
  | sign (e : Std.U32) (m : Array Std.U8 40#usize)
  | signAgain (e : Std.U32) (m : Array Std.U8 40#usize)

/-- More than one thread needs the assumption about `parallel::search`. -/
def Call.Allowed : Call → Prop
  | withThreads n => n.val ≤ 1 ∨ ParallelSearch
  | _ => True

/-- The leaf index and the message that a call asks to sign. -/
def Call.request : Call → Option (Std.U32 × Array Std.U8 40#usize)
  | sign e m => some (e, m)
  | signAgain e m => some (e, m)
  | _ => none

/-- What a call gives: `none` if it does not sign. -/
abbrev Answer := Option (core.result.Result (Array Std.U8 2264#usize) signer.Refused)

/-- Makes one call. -/
def Call.make (s : signer.Signer) : Call → Result (Answer × signer.Signer)
  | prepare e => do
    let s ← signer.Signer.prepare s e
    ok (none, s)
  | withThreads n => do
    let s ← signer.Signer.with_threads s n
    ok (none, s)
  | sign e m => do
    let (r, s) ← signer.Signer.sign s e m
    ok (some r, s)
  | signAgain e m => do
    let (r, s) ← signer.Signer.sign_again_at_used_leaf s e m
    ok (some r, s)

/-- Makes the calls one after the other. Gives the answers and the signer at the end. -/
def signerAll (s : signer.Signer) : List Call → Result (List Answer × signer.Signer)
  | [] => ok ([], s)
  | c :: calls => do
    let (r, s) ← c.make s
    let (rest, s) ← signerAll s calls
    ok (r :: rest, s)

/-! ### What the calls did -/

/-- Call `i`, of either kind, gave the signature `x` for the leaf index `e` and the message `m`. -/
def Signed (calls : List Call) (out : List Answer) (i : ℕ) (e : Std.U32)
    (m : Array Std.U8 40#usize) (x : Array Std.U8 2264#usize) : Prop :=
  (∃ c, calls[i]? = some c ∧ c.request = some (e, m)) ∧ out[i]? = some (some (.Ok x))

/-- Where a `sign` gave a signature, the leaf index is not below `start`, and it is above that of
every signature before, of either kind. -/
def Once (start : ℕ) (calls : List Call) (out : List Answer) : Prop :=
  ∀ j e m x, calls[j]? = some (.sign e m) → out[j]? = some (some (.Ok x)) →
    start ≤ e.val ∧ ∀ i < j, ∀ e' m' y, Signed calls out i e' m' y → e'.val < e.val

/-- What holds of calls to a signer of the key `sk` whose next leaf index goes from `start` to
`stop`. -/
structure History (sk : Spec.SecretKey) (start stop : ℕ) (calls : List Call)
    (out : List Answer) : Prop where
  length : out.length = calls.length
  le : start ≤ stop
  spec : ∀ i e m x, Signed calls out i e m x →
    run (Spec.sign sk e.val (bytes m.val)) = some (bytes x.val)
  below : ∀ i e m x, Signed calls out i e m x → e.val < stop
  once : Once start calls out

theorem History.nil (sk : Spec.SecretKey) (n : ℕ) : History sk n n [] [] where
  length := rfl
  le := le_rfl
  spec i e m x h := by simp [Signed] at h
  below i e m x h := by simp [Signed] at h
  once j e m x h := by simp at h

/-- A signature in two lists of calls is in the first or in the second. -/
theorem Signed.append {c c' : List Call} {o o' : List Answer} (hl : o.length = c.length) {i : ℕ}
    {e : Std.U32} {m : Array Std.U8 40#usize} {x : Array Std.U8 2264#usize}
    (h : Signed (c ++ c') (o ++ o') i e m x) :
    (i < c.length ∧ Signed c o i e m x) ∨
      (c.length ≤ i ∧ Signed c' o' (i - c.length) e m x) := by
  rcases Nat.lt_or_ge i c.length with hi | hi
  · rw [Signed, List.getElem?_append_left hi, List.getElem?_append_left (hl ▸ hi)] at h
    exact .inl ⟨hi, h⟩
  · rw [Signed, List.getElem?_append_right hi, List.getElem?_append_right (hl ▸ hi), hl] at h
    exact .inr ⟨hi, h⟩

/-- More calls, from the leaf index where the first ones stopped. -/
theorem History.append {sk : Spec.SecretKey} {start mid stop : ℕ} {c c' : List Call}
    {o o' : List Answer} (h : History sk start mid c o) (h' : History sk mid stop c' o') :
    History sk start stop (c ++ c') (o ++ o') where
  length := by rw [List.length_append, List.length_append, h.length, h'.length]
  le := h.le.trans h'.le
  spec i e m x hs := by
    rcases hs.append h.length with ⟨_, hs⟩ | ⟨_, hs⟩
    · exact h.spec _ _ _ _ hs
    · exact h'.spec _ _ _ _ hs
  below i e m x hs := by
    rcases hs.append h.length with ⟨_, hs⟩ | ⟨_, hs⟩
    · exact (h.below _ _ _ _ hs).trans_le h'.le
    · exact h'.below _ _ _ _ hs
  once j e m x hc ho := by
    have hl := h.length
    rcases Nat.lt_or_ge j c.length with hj | hj
    · rw [List.getElem?_append_left hj] at hc
      rw [List.getElem?_append_left (hl ▸ hj)] at ho
      obtain ⟨h1, h2⟩ := h.once j e m x hc ho
      refine ⟨h1, fun i hi e' m' y hs ↦ ?_⟩
      rcases hs.append hl with ⟨_, hs⟩ | ⟨hi', _⟩
      · exact h2 i hi _ _ _ hs
      · omega
    · rw [List.getElem?_append_right hj] at hc
      rw [List.getElem?_append_right (hl ▸ hj), hl] at ho
      obtain ⟨h1, h2⟩ := h'.once _ e m x hc ho
      refine ⟨h.le.trans h1, fun i hi e' m' y hs ↦ ?_⟩
      rcases hs.append hl with ⟨_, hs⟩ | ⟨hi', hs⟩
      · exact (h.below _ _ _ _ hs).trans_le h1
      · exact h2 _ (by omega) _ _ _ hs

/-- One call. -/
theorem History.one {sk : Spec.SecretKey} {start stop : ℕ} {c : Call} {r : Answer}
    (hle : start ≤ stop)
    (h : ∀ e m x, c.request = some (e, m) → r = some (.Ok x) →
      run (Spec.sign sk e.val (bytes m.val)) = some (bytes x.val) ∧ e.val < stop)
    (h' : ∀ e m x, c = .sign e m → r = some (.Ok x) → start ≤ e.val) :
    History sk start stop [c] [r] := by
  have key : ∀ i e m x, Signed [c] [r] i e m x → c.request = some (e, m) ∧ r = some (.Ok x) := by
    rintro i e m x ⟨⟨c', h1, h2⟩, h3⟩
    cases i with
    | zero =>
      obtain rfl : c = c' := by simpa using h1
      exact ⟨h2, by simpa using h3⟩
    | succ i => simp at h1
  refine ⟨rfl, hle, fun i e m x hs ↦ (h e m x (key i e m x hs).1 (key i e m x hs).2).1,
    fun i e m x hs ↦ (h e m x (key i e m x hs).1 (key i e m x hs).2).2, fun j e m x hc ho ↦ ?_⟩
  cases j with
  | zero => exact ⟨h' e m x (by simpa using hc) (by simpa using ho), fun i hi ↦ by omega⟩
  | succ j => simp at hc

/-! ### The calls -/

theorem Call.make.spec (s : signer.Signer) (hs : SignerHolds s) (c : Call) (hc : c.Allowed) :
    c.make s ⦃ (r, s') => SignerHolds s' ∧ s'.key = s.key ∧
      History (secretKey s.key) s.next.val s'.next.val [c] [r] ⦄ := by
  cases c with
  | prepare e =>
    refine WP.spec_bind (Signer.prepare.spec s hs e) fun s' ⟨h1, h2, h3⟩ ↦ ?_
    exact (WP.spec_ok _).2 ⟨h1, h2, .one (by rw [h3]) (fun _ _ _ h ↦ by cases h)
      fun _ _ _ h ↦ by cases h⟩
  | withThreads n =>
    refine WP.spec_bind (Signer.with_threads.spec s hs n hc) fun s' ⟨h1, h2, h3⟩ ↦ ?_
    exact (WP.spec_ok _).2 ⟨h1, h2, .one (by rw [h3]) (fun _ _ _ h ↦ by cases h)
      fun _ _ _ h ↦ by cases h⟩
  | sign e m =>
    refine WP.spec_bind (Signer.sign.spec s hs e m) fun (r, s') ⟨h1, h2, h3⟩ ↦ ?_
    refine (WP.spec_ok _).2 ⟨h1, h2, ?_⟩
    split_ifs at h3 with ho hu
    · obtain ⟨rfl, rfl⟩ := h3
      exact .one le_rfl (fun _ _ _ _ h ↦ by cases h) fun _ _ _ _ h ↦ by cases h
    · obtain ⟨rfl, rfl⟩ := h3
      exact .one le_rfl (fun _ _ _ _ h ↦ by cases h) fun _ _ _ _ h ↦ by cases h
    · obtain ⟨h3, h4⟩ := h3
      refine .one (by omega) (fun e' m' x h h5 ↦ ?_) fun e' m' x h _ ↦ ?_
      · cases h
        cases h5
        refine ⟨?_, by omega⟩
        split at h4
        · cases h4
        · next z hz => obtain ⟨y, hy, rfl⟩ := h4; cases hy; exact hz
      · cases h
        omega
  | signAgain e m =>
    refine WP.spec_bind (Signer.sign_again.spec s hs e m) fun (r, s') ⟨h1, h2, h3⟩ ↦ ?_
    refine (WP.spec_ok _).2 ⟨h1, h2, ?_⟩
    split_ifs at h3 with ho
    · obtain ⟨rfl, rfl⟩ := h3
      exact .one le_rfl (fun _ _ _ _ h ↦ by cases h) fun _ _ _ h ↦ by cases h
    · obtain ⟨h3, h4⟩ := h3
      refine .one (by omega) (fun e' m' x h h5 ↦ ?_) fun _ _ _ h ↦ by cases h
      cases h
      cases h5
      refine ⟨?_, by omega⟩
      split at h4
      · cases h4
      · next z hz => obtain ⟨y, hy, rfl⟩ := h4; cases hy; exact hz

/-- Any calls return, keep the signer right and have the properties of `History`. -/
theorem signerAll.spec (s : signer.Signer) (hs : SignerHolds s) (calls : List Call)
    (hc : ∀ c ∈ calls, c.Allowed) :
    signerAll s calls ⦃ (out, s') => SignerHolds s' ∧ s'.key = s.key ∧
      History (secretKey s.key) s.next.val s'.next.val calls out ⦄ := by
  induction calls generalizing s with
  | nil => exact (WP.spec_ok _).2 ⟨hs, rfl, .nil _ _⟩
  | cons c calls ih =>
    rw [signerAll]
    refine WP.spec_bind (Call.make.spec s hs c (hc c (by simp))) fun (r, s1) ⟨h1, h2, h3⟩ ↦ ?_
    refine WP.spec_bind (ih s1 h1 fun c h ↦ hc c (by simp [h])) fun (rest, s2) ⟨h4, h5, h6⟩ ↦ ?_
    exact (WP.spec_ok _).2 ⟨h4, h5.trans h2, h3.append (h2 ▸ h6)⟩

/-- `Signer::sign` never signs at a leaf index that signed before: where it signs, every signature
before, of either kind, is at a lower index. Nor does it sign below the index it starts from. -/
theorem signerAll.once (s : signer.Signer) (hs : SignerHolds s) (calls : List Call)
    (hc : ∀ c ∈ calls, c.Allowed) :
    signerAll s calls ⦃ (out, _) => out.length = calls.length ∧ Once s.next.val calls out ⦄ :=
  WP.spec_mono (signerAll.spec s hs calls hc) fun (_, _) ⟨_, _, h⟩ ↦ ⟨h.length, h.once⟩

/-- The same across a restart: the owner stores `next_leaf`, and makes a new signer of the key with
it. The calls to both signers are like calls to one. -/
theorem signerAll.restart (s : signer.Signer) (hs : SignerHolds s) (calls calls' : List Call)
    (hc : ∀ c ∈ calls, c.Allowed) (hc' : ∀ c ∈ calls', c.Allowed) (k : scheme.SecretKey)
    (hk : Valid k) (h : secretKey k = secretKey s.key) :
    (do
      let (out, s1) ← signerAll s calls
      let next ← signer.Signer.next_leaf s1
      let t ← signer.Signer.new k next
      let (out', t1) ← signerAll t calls'
      ok (out ++ out', t1)) ⦃ (out, t1) => SignerHolds t1 ∧ t1.key = k ∧
        History (secretKey s.key) s.next.val t1.next.val (calls ++ calls') out ∧
        Once s.next.val (calls ++ calls') out ⦄ := by
  refine WP.spec_bind (signerAll.spec s hs calls hc) fun (out, s1) ⟨_, _, h1⟩ ↦ ?_
  simp only [signer.Signer.next_leaf, bind_ok]
  refine WP.spec_bind (Signer.new.spec k hk s1.next) fun t ⟨h2, h3, h4⟩ ↦ ?_
  refine WP.spec_bind (signerAll.spec t h2 calls' hc') fun (out', t1) ⟨h5, h6, h7⟩ ↦ ?_
  rw [h3, h, h4] at h7
  exact (WP.spec_ok _).2 ⟨h5, h6.trans h3, h1.append h7, (h1.append h7).once⟩

/-- Two signers of the same key give the same signature of a message at a leaf index, whatever calls
each got, in whatever order. -/
theorem signerAll.deterministic (s t : signer.Signer) (hs : SignerHolds s) (ht : SignerHolds t)
    (h : secretKey s.key = secretKey t.key) (calls calls' : List Call)
    (hc : ∀ c ∈ calls, c.Allowed) (hc' : ∀ c ∈ calls', c.Allowed) :
    ∃ out out' s' t', signerAll s calls = ok (out, s') ∧ signerAll t calls' = ok (out', t') ∧
      ∀ i j e m x y, Signed calls out i e m x → Signed calls' out' j e m y → x = y := by
  obtain ⟨⟨out, s'⟩, h1, -, -, h2⟩ := exists_ok (signerAll.spec s hs calls hc)
  obtain ⟨⟨out', t'⟩, h3, -, -, h4⟩ := exists_ok (signerAll.spec t ht calls' hc')
  refine ⟨out, out', s', t', h1, h3, fun i j e m x y hx hy ↦ ?_⟩
  have := (h2.spec i e m x hx).symm.trans (h ▸ h4.spec j e m y hy)
  exact (Array.eq_iff _ _).2 (bytes_injective (Option.some.inj this))

end libxmss.Proofs
