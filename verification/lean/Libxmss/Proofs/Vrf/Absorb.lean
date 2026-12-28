import Libxmss.Proofs.Lanes.Arrays
import Libxmss.Proofs.Vrf.Shake

/-! # leanVRF: messages of whole words

Every message that the engine hashes for a leaf or a node is a string of whole words, so each word
of the state is one lane of one part of the message. -/

open Aeneas Aeneas.Std Result
open leanXMSS leanXMSS.Spec leanXMSS.Keccak libxmss.Proofs.Hash

namespace libxmss.Proofs.Vrf

variable {S : Type} [Inhabited S] {L : kernels.Lane S} (K : Lawful L)

/-- The lanes of `a ++ b` within `a`, which is `n` words. -/
theorem lane_append_left {a b : Bytes} {n i : ℕ} (h : a.length = 8 * n) (hi : i < n) :
    littleEndianLane (a ++ b) i = littleEndianLane a i :=
  lane_congr fun _ _ ↦ List.getD_append _ _ _ _ (by omega)

/-- The lanes of `a ++ b` after `a`, which is `n` words. -/
theorem lane_append_right {a b : Bytes} {n : ℕ} (h : a.length = 8 * n) (i : ℕ) :
    littleEndianLane (a ++ b) (n + i) = littleEndianLane b i :=
  lane_congr fun t _ ↦ by
    rw [List.getD_append_right _ _ _ _ (by omega), h, show 8 * (n + i) + t - 8 * n = 8 * i + t by omega]

/-- The word of a word's bytes. -/
theorem lane_of_wordBytes (w : UInt64) : littleEndianLane (wordBytes w) 0 = w := by
  have := ((flatMap_words (fun _ ↦ w) 1 (wordBytes w)).1 (by simp)).2 0 (by decide)
  exact this.symm

/-- Strings of `n` words with the same lanes are equal. -/
theorem ext_lanes (n : ℕ) {a b : Bytes} (ha : a.length = 8 * n) (hb : b.length = 8 * n)
    (h : ∀ i < n, littleEndianLane a i = littleEndianLane b i) : a = b :=
  ((flatMap_words (littleEndianLane a) n a).2 ⟨ha, fun _ _ ↦ rfl⟩).symm.trans
    ((flatMap_words (littleEndianLane a) n b).2 ⟨hb, h⟩)

/-- A byte of Rust's bytes. -/
theorem bytes_getD (l : List Std.U8) {i : ℕ} (h : i < l.length) :
    byte l[i]! = (bytes l).getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa [bytes] using h), getElem!_pos l i h]
  simp [bytes]

/-- A word from its value. -/
theorem word_eq_ofNat (x : Std.U64) : word x = UInt64.ofNat x.val := by
  refine UInt64.toNat_inj.1 ?_
  rw [UInt64.toNat_ofNat']
  exact (Nat.mod_eq_of_lt x.bv.isLt).symm

theorem littleEndian_length (n s : ℕ) : (LeanVrf.littleEndian n s).length = n := by
  simp [LeanVrf.littleEndian]

/-- The word of a number's eight bytes is the number. -/
theorem littleEndian_lane (s : ℕ) :
    littleEndianLane (LeanVrf.littleEndian 8 s) 0 = UInt64.ofNat s := by
  refine uint64_ext fun t ht ↦ ?_
  have hq : t / 8 < 8 := by omega
  rw [littleEndianLane_bit _ _ _ ht, Nat.mul_zero, Nat.zero_add, LeanVrf.littleEndian,
    List.getD_eq_getElem _ _ (by simpa using hq), List.getElem_map, List.getElem_range]
  change (BitVec.ofNat 8 _).getLsbD _ = (BitVec.ofNat 64 s).getLsbD t
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.div_add_mod]
  simp [ht, Nat.mod_lt]

/-- The state of a last block of `n` words: the words, then those of the padding. -/
theorem blockWords_whole (first : UInt8) (d : Bytes) (n : ℕ) (h : d.length = 8 * n) (hn : n < 17) :
    blockWords first d = (List.range n).map (littleEndianLane d) ++
      ((List.range (17 - n)).map
        (littleEndianLane (first :: (List.replicate (134 - 8 * n) 0 ++ [0x80]))) ++
          List.replicate 8 0) := by
  rw [blockWords, padBlock_eq _ _ (by omega), h]
  conv_lhs => rw [show 17 = n + (17 - n) by omega, List.range_add]
  rw [List.map_append, List.map_map, List.append_assoc]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun i hi ↦ ?_)
    (congrArg (· ++ _) (List.map_congr_left fun i _ ↦ ?_))
  · exact lane_append_left h (List.mem_range.1 hi)
  · exact lane_append_right h i

theorem shake40_eq (d : Bytes) :
    LeanVrf.shake40 d = (List.range 40).map (outByte (absorbed 0x1f d)) := by
  rw [LeanVrf.shake40, shake256_eq, run_shake256]
  rfl

theorem shake40_length (d : Bytes) : (LeanVrf.shake40 d).length = 40 := by
  simp [shake40_eq]

/-- A state that holds a padded message is, once permuted, the five words of its hash. -/
theorem shake40_lanes (a : Array S 25#usize) (k : ℕ) (d : Bytes) (hd : d.length < 136)
    (h : a.val.map (K.lane · k) = blockWords 0x1f d) (i : ℕ) (hi : i < 5) :
    Keccak.lane (keccakF1600 (K.state a k)) i = littleEndianLane (LeanVrf.shake40 d) i := by
  rw [shake40_eq, ← output_lane _ _ _ (by omega), Nat.div_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), ← absorbed_block K a k 0x1f d hd h]
  rfl

end libxmss.Proofs.Vrf
