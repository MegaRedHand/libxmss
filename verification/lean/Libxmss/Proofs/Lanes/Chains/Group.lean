import Libxmss.Proofs.Lanes.Arrays

/-! # Groups of chains: found, loaded into the lanes and stored back -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

instance : Inhabited lanes.Key := ⟨⟨Array.repeat 3#usize 0#u64, 0#u32⟩⟩

/-- Chain `i` takes step `j`. -/
def Active (a b : Array Std.U8 640#usize) (j i : ℕ) : Prop := a.val[i]!.val ≤ j ∧ j < b.val[i]!.val

/-- The first `n` entries of `g` are the chains in `lo..hi` that take step `j`, each once. -/
structure Grouped (a b : Array Std.U8 640#usize) (j : ℕ) (g : Array Std.Usize 8#usize)
    (n lo hi : ℕ) : Prop where
  lt : ∀ k < 8, g.val[k]!.val < 640
  mem : ∀ k < n, lo ≤ g.val[k]!.val ∧ g.val[k]!.val < hi ∧ Active a b j g.val[k]!.val
  inj : ∀ k < n, ∀ k' < n, g.val[k]!.val = g.val[k']!.val → k = k'
  all : ∀ i, lo ≤ i → i < hi → Active a b j i → ∃ k < n, g.val[k]!.val = i

/-- A chain that does not take the step is passed over. -/
theorem Grouped.skip {a b : Array Std.U8 640#usize} {j n lo hi : ℕ} {g : Array Std.Usize 8#usize}
    (h : Grouped a b j g n lo hi) (hi' : ¬ Active a b j hi) : Grouped a b j g n lo (hi + 1) where
  lt := h.lt
  mem k hk := ⟨(h.mem k hk).1, by have := (h.mem k hk).2.1; omega, (h.mem k hk).2.2⟩
  inj := h.inj
  all i h1 h2 h3 := h.all i h1 (by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h4 | h4
    · exact h4
    · exact absurd (h4 ▸ h3) hi') h3

/-- A chain that takes the step is added. -/
theorem Grouped.push {a b : Array Std.U8 640#usize} {j n lo hi : ℕ} {g g' : Array Std.Usize 8#usize}
    {x : Std.Usize} (h : Grouped a b j g n lo hi) (hi' : Active a b j hi) (hlo : lo ≤ hi)
    (hx : x.val = hi) (h640 : hi < 640)
    (hg : ∀ k, g'.val[k]! = if k = n then x else g.val[k]!) :
    Grouped a b j g' (n + 1) lo (hi + 1) := by
  have hn : g'.val[n]!.val = hi := by rw [hg, ite_eq_left rfl, hx]
  have ho : ∀ k, k ≠ n → g'.val[k]!.val = g.val[k]!.val := fun k hk ↦ by rw [hg, ite_eq_right hk]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk k' hk' he ↦ ?_, fun i h1 h2 h3 ↦ ?_⟩
  · by_cases hkn : k = n
    · rw [hkn, hn]; exact h640
    · rw [ho k hkn]; exact h.lt k hk
  · by_cases hkn : k = n
    · rw [hkn, hn]; exact ⟨hlo, by omega, hi'⟩
    · rw [ho k hkn]
      have := h.mem k (by omega)
      exact ⟨this.1, by omega, this.2.2⟩
  · by_cases hkn : k = n <;> by_cases hkn' : k' = n
    · omega
    · rw [hkn, hn, ho k' hkn'] at he
      have := (h.mem k' (by omega)).2.1
      omega
    · rw [hkn', hn, ho k hkn] at he
      have := (h.mem k (by omega)).2.1
      omega
    · rw [ho k hkn, ho k' hkn'] at he
      exact h.inj k (by omega) k' (by omega) he
  · by_cases hih : i = hi
    · exact ⟨n, by omega, by rw [hn, hih]⟩
    · obtain ⟨k, hk, he⟩ := h.all i h1 (by omega) h3
      exact ⟨k, by omega, by rw [ho k (by omega), he]⟩

omit [Inhabited S] in
include K in
theorem group_loop.spec (n : ℕ) (c : lanes.Chains) (j : Std.U8) (stop : Std.Usize)
    (hs : stop.val ≤ 640) (lo : ℕ) (g : Array Std.Usize 8#usize) (i start : Std.Usize)
    (hn : stop.val - start.val ≤ n) (hi : i.val ≤ K.width) (hlo : lo ≤ start.val)
    (hle : start.val ≤ stop.val) (hg : Grouped c.«from» c.«to» j.val g i.val lo start.val) :
    lanes.group_loop L c j stop g i start ⦃ r =>
      Grouped c.«from» c.«to» j.val r.1 r.2.1.val lo r.2.2.val ∧ r.2.1.val ≤ K.width ∧
        r.2.2.val ≤ stop.val ∧ start.val ≤ r.2.2.val ∧
        (start.val < stop.val → i.val < K.width → start.val < r.2.2.val) ⦄ := by
  have h8 := K.width_le
  induction n generalizing g i start with
  | zero =>
    rw [lanes.group_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨hg, hi, hle, le_rfl, fun h ↦ by omega⟩
  | succ n ih =>
    rw [lanes.group_loop]
    by_cases hlt : start < stop
    · have hlt' : start.val < stop.val := by scalar_tac
      rw [ite_eq_left hlt]
      refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
      by_cases hiw : i < w
      · have hiw' : i.val < K.width := by scalar_tac
        rw [ite_eq_left hiw]
        refine WP.spec_bind (index.spec c.«from» start (by simp; omega)) fun x hx ↦ ?_
        refine WP.spec_bind (Pₘ := fun r ↦ r.2.val ≤ K.width ∧
          Grouped c.«from» c.«to» j.val r.1 r.2.val lo (start.val + 1)) ?_ ?_
        · by_cases h1 : x ≤ j
          · rw [ite_eq_left h1]
            refine WP.spec_bind (index.spec c.«to» start (by simp; omega)) fun y hy ↦ ?_
            by_cases h2 : j < y
            · rw [ite_eq_left h2]
              refine WP.spec_bind (update.spec g i start (by simp; omega)) fun g1 hg1 ↦ ?_
              refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun i1 hi1 ↦ ?_
              have hi1 : i1.val = i.val + 1 := by simpa using hi1
              rw [WP.spec_ok, hi1]
              exact ⟨by omega, hg.push ⟨by rw [← hx]; scalar_tac, by rw [← hy]; scalar_tac⟩ hlo rfl
                (by omega) hg1⟩
            · rw [ite_eq_right h2, WP.spec_ok]
              exact ⟨hi, hg.skip fun h ↦ h2 (by have := h.2; rw [← hy] at this; scalar_tac)⟩
          · rw [ite_eq_right h1, WP.spec_ok]
            exact ⟨hi, hg.skip fun h ↦ h1 (by have := h.1; rw [← hx] at this; scalar_tac)⟩
        · rintro ⟨g1, i1⟩ ⟨h1, h2⟩
          refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun s1 hs1 ↦ ?_
          have hs1 : s1.val = start.val + 1 := by simpa using hs1
          refine WP.spec_mono (ih g1 i1 s1 (by omega) h1 (by omega) (by omega) (by rwa [hs1]))
            fun r hr ↦ ?_
          obtain ⟨r1, r2, r3, r4, -⟩ := hr
          exact ⟨r1, r2, r3, by omega, fun _ _ ↦ by omega⟩
      · rw [ite_eq_right hiw, WP.spec_ok]
        exact ⟨hg, hi, hle, le_rfl, fun _ h ↦ absurd h (by scalar_tac)⟩
    · rw [ite_eq_right hlt, WP.spec_ok]
      exact ⟨hg, hi, hle, le_rfl, fun h ↦ absurd h (by scalar_tac)⟩

omit [Inhabited S] in
include K in
/-- `group` lists the next chains in `start..stop` that take step `j`, up to one for each lane. -/
theorem group.spec (c : lanes.Chains) (j : Std.U8) (start stop : Std.Usize) (hs : stop.val ≤ 640)
    (h : start.val < stop.val) : lanes.group L c j start stop ⦃ g =>
      Grouped c.«from» c.«to» j.val g.chains g.count.val start.val g.next.val ∧
        g.count.val ≤ K.width ∧ g.next.val ≤ stop.val ∧ start.val < g.next.val ⦄ := by
  rw [lanes.group]
  refine WP.spec_bind (group_loop.spec K _ c j stop hs start.val _ 0#usize start le_rfl (by simp)
    le_rfl h.le ⟨fun k hk ↦ ?_, fun k hk ↦ by simp at hk, fun k hk ↦ by simp at hk,
      fun i h1 h2 ↦ by omega⟩) ?_
  · rw [repeat_get _ _ _ (by simpa using hk)]; simp
  · rintro ⟨g, i, s⟩ ⟨h1, h2, h3, -, h5⟩
    change (ok ⟨g, i, s⟩ : Result lanes.Group) ⦃ _ ⦄
    rw [WP.spec_ok]
    exact ⟨h1, h2, h3, h5 h K.width_pos⟩

/-- The arrays that `load_group` fills, up to lane `n`. -/
structure Loaded (keys : Array lanes.Key 8#usize) (c : lanes.Chains) (g : Array Std.Usize 8#usize)
    (p : Array (Array Std.U64 3#usize) 8#usize) (e i : Array Std.U64 8#usize)
    (v : Array (Array Std.U64 3#usize) 8#usize) (n : ℕ) : Prop where
  p : ∀ k < n, p.val[k]! = (keys.val[g.val[k]!.val / 80]!).p
  e : ∀ k < n, word e.val[k]! = field (keys.val[g.val[k]!.val / 80]!).e.val
  i : ∀ k < n, word i.val[k]! = field (g.val[k]!.val % 80)
  v : ∀ k < n, v.val[k]! = c.values.val[g.val[k]!.val]!

omit [Inhabited S] in
include K in
theorem load_group_loop.spec (n : ℕ) (keys : Array lanes.Key 8#usize) (c : lanes.Chains)
    (g : lanes.Group) (hg : ∀ k < 8, g.chains.val[k]!.val < 640)
    (p : Array (Array Std.U64 3#usize) 8#usize) (e i : Array Std.U64 8#usize)
    (v : Array (Array Std.U64 3#usize) 8#usize) (k : Std.Usize) (hn : k.val + n = K.width)
    (h : Loaded keys c g.chains p e i v k.val) :
    lanes.load_group_loop L keys c g p e i v k ⦃ r =>
      Loaded keys c g.chains r.1 r.2.1 r.2.2.1 r.2.2.2 K.width ⦄ := by
  have h8 := K.width_le
  induction n generalizing p e i v k with
  | zero =>
    rw [lanes.load_group_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    rwa [show k.val = K.width by omega] at h
  | succ n ih =>
    have hV : wots.V.val = 80 := by simp [wots.V]
    have hk := hg k.val (by omega)
    rw [lanes.load_group_loop]
    refine WP.spec_bind K.WIDTH fun w hw ↦ ?_
    rw [ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (index.spec g.chains k (by simp; omega)) fun x hx ↦ ?_
    rw [← hx] at hk
    refine WP.spec_bind (Usize.div_spec x (by omega)) fun d hd ↦ ?_
    rw [hV] at hd
    refine WP.spec_bind (index.spec keys d (by simp; omega)) fun key hkey ↦ ?_
    refine WP.spec_bind (update.spec p k key.p (by simp; omega)) fun p1 hp1 ↦ ?_
    refine WP.spec_bind (swap.spec key.e) fun y hy ↦ ?_
    refine WP.spec_bind (update.spec e k y (by simp; omega)) fun e1 he1 ↦ ?_
    refine WP.spec_bind (Usize.rem_spec x (by omega)) fun m hm ↦ ?_
    rw [hV] at hm
    simp only [lift, bind_ok]
    refine WP.spec_bind (swap.spec _) fun y2 hy2 ↦ ?_
    rw [cast_u32.spec m (by omega)] at hy2
    refine WP.spec_bind (update.spec i k y2 (by simp; omega)) fun i1 hi1 ↦ ?_
    refine WP.spec_bind (index.spec c.values x (by simp; omega)) fun a ha ↦ ?_
    refine WP.spec_bind (update.spec v k a (by simp; omega)) fun v1 hv1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    refine ih p1 e1 i1 v1 k1 (by omega) ⟨fun l hl ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_⟩
      <;> rcases Nat.lt_succ_iff_lt_or_eq.1 (hk1 ▸ hl) with hl | rfl
    · rw [hp1, ite_eq_right (by omega), h.p l hl]
    · rw [hp1, ite_eq_left rfl, hkey, hd, hx]
    · rw [he1, ite_eq_right (by omega), h.e l hl]
    · rw [he1, ite_eq_left rfl, hy, hkey, hd, hx]
    · rw [hi1, ite_eq_right (by omega), h.i l hl]
    · rw [hi1, ite_eq_left rfl, hy2, hm, hx]
    · rw [hv1, ite_eq_right (by omega), h.v l hl]
    · rw [hv1, ite_eq_left rfl, ha, hx]

include K in
/-- Lane `k` gets the inputs of chain `g.chains[k]`. -/
theorem load_group.spec (keys : Array lanes.Key 8#usize) (c : lanes.Chains)
    (g : lanes.Group) (hg : ∀ k < 8, g.chains.val[k]!.val < 640) :
    lanes.load_group L keys c g ⦃ s => ∀ k < K.width,
      let i := g.chains.val[k]!.val
      (∀ P, Holds (keys.val[i / 80]!).p P → K.Holds s.p k P) ∧
        K.lane s.e k = field (keys.val[i / 80]!).e.val ∧ K.lane s.chain k = field (i % 80) ∧
        ∀ x, Holds c.values.val[i]! x → K.Holds s.value k x ⦄ := by
  have h8 := K.width_le
  rw [lanes.load_group]
  refine WP.spec_bind (load_group_loop.spec K K.width keys c g hg _ _ _ _ 0#usize (by simp)
    ⟨fun k hk ↦ by simp at hk, fun k hk ↦ by simp at hk, fun k hk ↦ by simp at hk,
      fun k hk ↦ by simp at hk⟩) ?_
  rintro ⟨p, e, i, v⟩ h
  refine WP.spec_bind (lanes_load.spec K p) fun p1 hp1 ↦ ?_
  simp only [lift, bind_ok]
  refine WP.spec_bind (K.load _ 0#usize (by simp; omega)) fun e1 he1 ↦ ?_
  refine WP.spec_bind (K.load _ 0#usize (by simp; omega)) fun i1 hi1 ↦ ?_
  refine WP.spec_bind (lanes_load.spec K v) fun v1 hv1 ↦ ?_
  rw [WP.spec_ok]
  refine fun k hk ↦ ⟨fun P hP ↦ hp1 k hk P (by rwa [h.p k hk]), ?_, ?_,
    fun x hx ↦ hv1 k hk x (by rwa [h.v k hk])⟩
  · rw [he1 k hk, ← h.e k hk, Array.val_to_slice, show (0#usize).val + k = k by simp]
  · rw [hi1 k hk, ← h.i k hk, Array.val_to_slice, show (0#usize).val + k = k by simp]

include K in
/-- From lane `k` on, `store_group` writes each lane to its chain, and leaves the others. -/
theorem store_group_loop.spec (n : ℕ) (c : lanes.Chains) (g : lanes.Group) (v : Array S 3#usize)
    (hg : ∀ k < 8, g.chains.val[k]!.val < 640) (hc : g.count.val ≤ K.width)
    (hinj : ∀ k < g.count.val, ∀ k' < g.count.val,
      g.chains.val[k]!.val = g.chains.val[k']!.val → k = k')
    (k : Std.Usize) (hn : k.val + n = g.count.val) :
    lanes.store_group_loop L c g v k ⦃ c' => c'.«from» = c.«from» ∧ c'.«to» = c.«to» ∧
      (∀ l, k.val ≤ l → l < g.count.val → ∀ h, K.Holds v l h →
        Holds c'.values.val[g.chains.val[l]!.val]! h) ∧
      ∀ i, (∀ l, k.val ≤ l → l < g.count.val → g.chains.val[l]!.val ≠ i) →
        c'.values.val[i]! = c.values.val[i]! ⦄ := by
  have h8 := K.width_le
  induction n generalizing c k with
  | zero =>
    rw [lanes.store_group_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    exact ⟨rfl, rfl, fun l _ _ ↦ by omega, fun _ _ ↦ rfl⟩
  | succ n ih =>
    rw [lanes.store_group_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (lane_any.spec K v k (by omega)) fun a ha ↦ ?_
    refine WP.spec_bind (index.spec g.chains k (by simp; omega)) fun i hi ↦ ?_
    have hk := hg k.val (by omega)
    rw [← hi] at hk
    refine WP.spec_bind (update.spec c.values i a (by simpa using hk)) fun a1 ha1 ↦ ?_
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun k1 hk1 ↦ ?_
    have hk1 : k1.val = k.val + 1 := by simpa using hk1
    refine WP.spec_mono (ih { c with values := a1 } k1 (by omega)) fun c' hc' ↦ ?_
    obtain ⟨h1, h2, h3, h4⟩ := hc'
    refine ⟨h1, h2, fun l hl hlc h hh ↦ ?_, fun i' hi' ↦ ?_⟩
    · by_cases hlk : l = k.val
      · subst hlk
        rw [h4 _ fun l' h5 h6 h7 ↦ by have := hinj l' h6 k.val hlc h7; omega]
        rw [ha1, ite_eq_left (by rw [hi])]
        exact ha h hh
      · exact h3 l (by omega) hlc h hh
    · rw [h4 i' fun l h5 h6 ↦ hi' l (by omega) h6, ha1, ite_eq_right]
      rw [hi]
      exact fun h ↦ hi' k.val le_rfl (by omega) h.symm

end libxmss.Proofs
