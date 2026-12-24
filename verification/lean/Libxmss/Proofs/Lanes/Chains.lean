import Libxmss.Proofs.Lanes.Chains.Steps
import Libxmss.Proofs.Wots

/-! # The chains of the engine are the specification's -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec

namespace libxmss.Proofs

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

include K in
/-- From step `j` on, each chain walks from `from`, or from `j` if it is past `from`. -/
theorem advance_loop.spec (m : ℕ) (keys : Array lanes.Key 8#usize) (c : lanes.Chains)
    (count : Std.Usize) (hc : count.val ≤ 8) (hto : ∀ i < 640, c.«to».val[i]!.val ≤ 3) (j : Std.U8)
    (hj : j.val + m = 3) :
    lanes.advance_loop L keys c count j ⦃ c' => ∀ i < 80 * count.val, ∀ P x : Bytes,
      Holds (keys.val[i / 80]!).p P → Holds c.values.val[i]! x →
      Holds c'.values.val[i]! (run (Spec.chain P (keys.val[i / 80]!).e.val (i % 80) x
        (max c.«from».val[i]!.val j.val) c.«to».val[i]!.val)) ⦄ := by
  induction m generalizing c j with
  | zero =>
    rw [lanes.advance_loop, ite_eq_right (by scalar_tac), WP.spec_ok]
    intro i hi P x hP hx
    have := hto i (by omega)
    rwa [Wots.run_chain_done _ _ _ _ _ _ (by omega)]
  | succ m ih =>
    have hV : wots.V.val = 80 := by simp [wots.V]
    rw [lanes.advance_loop, ite_eq_left (by scalar_tac)]
    refine WP.spec_bind (UScalar.mul_spec (by rw [hV]; scalar_tac)) fun stop hs ↦ ?_
    rw [hV] at hs
    refine WP.spec_bind (steps.spec K keys c stop (by omega) j) fun c1 hc1 ↦ ?_
    obtain ⟨h1, h2, h3, -⟩ := hc1
    refine WP.spec_bind (UScalar.add_spec (by scalar_tac)) fun j1 hj1 ↦ ?_
    have hj1 : j1.val = j.val + 1 := by simpa using hj1
    refine WP.spec_mono (ih c1 (by rwa [h2]) j1 (by omega)) fun c2 hc2 ↦ ?_
    intro i hi P x hP hx
    obtain ⟨s1, s2⟩ := h3 i (by omega) (by omega)
    have h := hc2 i hi P
    rw [h1, h2, hj1] at h
    by_cases ha : Active c.«from» c.«to» j.val i
    · have h := h _ hP (s1 ha P x hP hx)
      obtain ⟨a1, a2⟩ := ha
      rw [Nat.max_eq_right (by omega)] at h ⊢
      rw [Wots.run_chain_step _ _ _ _ _ _ a2]
      exact h
    · have h := h x hP (by rwa [s2 ha])
      by_cases hf : j.val < c.«from».val[i]!.val
      · rw [Nat.max_eq_left (by omega)] at h ⊢
        exact h
      · have : c.«to».val[i]!.val ≤ j.val := by
          by_contra h'
          exact ha ⟨by omega, by omega⟩
        rw [Wots.run_chain_done _ _ _ _ _ _ (by omega)] at h ⊢
        exact h

include K in
/-- `advance` walks chain `i` of key `n` from position `from` to position `to`, for the first
`count` keys. -/
theorem advance.spec (keys : Array lanes.Key 8#usize) (c : lanes.Chains) (count : Std.Usize)
    (hc : count.val ≤ 8) (hto : ∀ i < 640, c.«to».val[i]!.val ≤ 3) :
    lanes.advance L keys c count ⦃ c' => ∀ n < count.val, ∀ i < 80, ∀ P x : Bytes,
      Holds (keys.val[n]!).p P → Holds c.values.val[80 * n + i]! x →
      Holds c'.values.val[80 * n + i]! (run (Spec.chain P (keys.val[n]!).e.val i x
        c.«from».val[80 * n + i]!.val c.«to».val[80 * n + i]!.val)) ⦄ := by
  refine WP.spec_mono (advance_loop.spec K 3 keys c count hc hto 0#u8 (by simp))
    fun c' h n hn i hi P x hP hx ↦ ?_
  have := h (80 * n + i) (by omega) P x
  rw [show (80 * n + i) / 80 = n by omega, show (80 * n + i) % 80 = i by omega,
    show (0#u8).val = 0 from rfl, Nat.max_zero] at this
  exact this hP hx

include K in
/-- The engine opens the same chain values as the scalar code. -/
theorem lanes_open.spec (p : Array Std.U8 20#usize) (seed : Array Std.U8 32#usize) (e : Std.U32)
    (x : Array Std.U8 80#usize) (hx : ∀ i < 80, x.val[i]!.val ≤ 3) :
    lanes.open L p seed e x ⦃ r =>
      bytes r.val = (run (do
        let starts ← Spec.wotsSecrets (bytes p.val) (bytes seed.val) e.val
        starts.zipIdx.mapM fun (start, i) ↦
          Spec.chain (bytes p.val) e.val i start 0 ((digitList x).getD i 0))).flatten ⦄ := by
  rw [lanes.open]
  refine WP.spec_bind (words_of.spec p) fun p1 hp ↦ ?_
  obtain ⟨s, hs⟩ := seed_words_ok K seed
  rw [hs, bind_ok]
  refine WP.spec_bind (swap.spec e) fun i hi ↦ ?_
  refine WP.spec_bind (K.splat i) fun t ht ↦ ?_
  have h1 := lanes_secrets.spec K p1 _ hp seed t
  rw [hs, bind_ok] at h1
  refine WP.spec_bind h1 fun starts hst ↦ ?_
  let f := fun i ↦ (run (Spec.wotsSecrets (bytes p.val) (bytes seed.val) e.val)).getD i []
  refine WP.spec_bind (open_loop0.spec K 80 x starts f (fun i hi' ↦ WP.spec_mono (hst i hi')
    fun v hv ↦ hv 0 K.width_pos e.val (by scalar_tac) (by rw [ht 0 K.width_pos, hi])) _ _ 0#usize
    (by simp) (fun k hk ↦ by simp at hk) fun k hk ↦ ?_) ?_
  · rw [repeat_get _ _ _ (by simpa using hk), ite_eq_right (by simp)]
  rintro ⟨v, b⟩ ⟨hv, hb⟩
  refine WP.spec_bind (advance.spec K _ _ 1#usize (by simp) fun k hk ↦ ?_) fun c hc ↦ ?_
  · rw [hb k hk]
    by_cases h : k < 80
    · rw [ite_eq_left h]; exact hx k h
    · rw [ite_eq_right h]; simp
  refine WP.spec_mono (open_loop1.spec 80 c (fun k ↦ run (Spec.chain (bytes p.val) e.val k (f k) 0
    ((digitList x).getD k 0))) (fun k hk ↦ ?_) _ 0#usize (by simp) fun k hk ↦ by simp at hk)
    fun r hr ↦ ?_
  · have := hc 0 (by simp) k hk (bytes p.val) (f k)
    rw [repeat_get _ _ _ (by simp), Nat.mul_zero, Nat.zero_add, hb k (by omega), ite_eq_left hk,
      repeat_get _ _ _ (by simp; omega)] at this
    rw [Wots.digitList_getD x k hk]
    have := this hp (hv k hk)
    simpa [hk] using this
  · rw [Wots.flatten_of_chunks r _ hr]
    simp only [run_bind, run_mapM]
    rw [secrets_eq, Wots.zipIdx_map_range, List.map_map]
    rfl

end libxmss.Proofs
