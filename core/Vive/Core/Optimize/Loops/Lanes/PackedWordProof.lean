-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.WordProof

namespace Vive.Core.Loops.Lanes.PackedWord

def fieldSize (bits : UInt64) : Prop := bits = 8 ∨ bits = 16 ∨ bits = 32

def field (bits word : UInt64) := word &&& ((~~~(0 : UInt64)) >>> (64 - bits))
def left (word pos : UInt64) := (word <<< pos) ||| (word >>> (0 - pos))
def right (word pos : UInt64) := (word >>> pos) ||| (word <<< (0 - pos))

private def bit (v : UInt64) := v.toBitVec.getLsbD
private def count (pos : UInt64) := pos.toNat % 64

private theorem eq_of_bits {a b : UInt64} (h : ∀ j < 64, bit a j = bit b j) : a = b :=
  UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq h)

private theorem amount (p : UInt64) : (p.toBitVec % 64).toNat = count p := by
  rw [BitVec.toNat_umod, UInt64.toNat_toBitVec]
  rfl

private theorem bit_or (a b : UInt64) (j : Nat) : bit (a ||| b) j = (bit a j || bit b j) := by
  simp [bit]

private theorem bit_and (a b : UInt64) (j : Nat) : bit (a &&& b) j = (bit a j && bit b j) := by
  simp [bit]

private theorem bit_out (v : UInt64) {j : Nat} (h : 64 ≤ j) : bit v j = false :=
  BitVec.getLsbD_ge _ _ h

private theorem bit_ones (j : Nat) : bit (~~~(0 : UInt64)) j = decide (j < 64) :=
  BitVec.getLsbD_allOnes

private theorem bit_leftShift (v p : UInt64) {j : Nat} (h : j < 64) :
    bit (v <<< p) j = (decide (count p ≤ j) && bit v (j - count p)) := by
  simp only [bit, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', amount, BitVec.getLsbD_shiftLeft]
  by_cases hp : count p ≤ j <;> simp [h, hp, Nat.lt_of_not_ge, Nat.not_lt.mpr]

private theorem bit_rightShift (v p : UInt64) (j : Nat) :
    bit (v >>> p) j = bit v (count p + j) := by
  simp only [bit, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', amount, BitVec.getLsbD_ushiftRight]

private theorem neg_count (p : UInt64) : count (0 - p) = (64 - count p) % 64 := by
  unfold count
  simp only [UInt64.toNat_sub, UInt64.toNat_ofNat]
  have := p.toNat_lt
  omega

private theorem add_count (p q : UInt64) : count (p + q) = (count p + count q) % 64 := by
  unfold count
  rw [UInt64.toNat_add]
  omega

private theorem aligned (bits i : UInt64) (width : fieldSize bits) : count (bits * i) + bits.toNat ≤ 64 := by
  unfold count
  rw [UInt64.toNat_mul]
  rcases width with rfl | rfl | rfl <;> simp <;> omega

private theorem bit_field (bits v : UInt64) (j : Nat) (pos : 0 < bits.toNat) (fits : bits.toNat ≤ 64) :
    bit (field bits v) j = (decide (j < bits.toNat) && bit v j) := by
  rw [field,bit_and,bit_rightShift,bit_ones]
  have shift : count (64 - bits) = 64 - bits.toNat := by
    unfold count
    simp only [UInt64.toNat_sub, UInt64.toNat_ofNat]
    omega
  have active : (count (64 - bits) + j < 64) = (j < bits.toNat) := propext (by rw [shift]; omega)
  simp [active, Bool.and_comm]

private theorem bit_left (v p : UInt64) {j : Nat} (h : j < 64) :
    bit (left v p) j = bit v ((64 + j - count p) % 64) := by
  rw [left,bit_or,bit_leftShift _ _ h,bit_rightShift,neg_count]
  have small : count p < 64 := Nat.mod_lt _ (by decide)
  by_cases zero : count p = 0
  · simp [zero, Nat.mod_eq_of_lt h]
  by_cases reach : count p ≤ j
  · have outside : 64 ≤ (64 - count p) % 64 + j := by omega
    rw [bit_out _ outside, show (64+j-count p)%64 = j - count p by omega]
    simp [reach]
  · rw [show (64+j-count p)%64 = (64-count p)%64 + j by omega]
    simp [reach]

private theorem bit_right (v p : UInt64) {j : Nat} (h : j < 64) :
    bit (right v p) j = bit v ((count p + j) % 64) := by
  have inverse : right v p = left v (0-p) := by
    unfold left right
    simp [UInt64.or_comm]
  rw [inverse,bit_left _ _ h,neg_count]
  have small : count p < 64 := Nat.mod_lt _ (by decide)
  congr 1
  omega


private theorem sizes (bits : UInt64) (width : fieldSize bits) :
    0 < bits.toNat ∧ bits.toNat ≤ 32 ∧ count bits = bits.toNat ∧
    (bits * 2).toNat = 2 * bits.toNat := by
  rcases width with rfl | rfl | rfl <;> decide

/-- An individual source field never straddles the 64-bit boundary. -/
theorem fold_lane (bits word i : UInt64) (width : fieldSize bits) :
    left (field bits word) (bits * i) = field bits word <<< (bits * i) := by
  obtain ⟨pos,small,_⟩ := sizes bits width
  have cap := aligned bits i width
  apply eq_of_bits
  intro j h
  rw [bit_left _ _ h,bit_leftShift _ _ h]
  by_cases reach : count (bits*i) ≤ j
  · rw [show (64+j-count (bits*i))%64 = j-count (bits*i) by omega]
    simp [reach]
  · rw [bit_field _ _ _ pos (by omega)]
    simp [reach, show ¬ (64+j-count (bits*i))%64 < bits.toNat by omega]

theorem store_lane (bits word i : UInt64) (width : fieldSize bits) :
    field bits (right word (bits * i)) = field bits (word >>> (bits * i)) := by
  obtain ⟨pos,small,_⟩ := sizes bits width
  have cap := aligned bits i width
  apply eq_of_bits
  intro j h
  rw [bit_field _ _ _ pos (by omega),bit_field _ _ _ pos (by omega),bit_right _ _ h,bit_rightShift]
  by_cases inside : j < bits.toNat
  · rw [Nat.mod_eq_of_lt (show count (bits*i) + j < 64 by omega)]
  · simp [inside]

private theorem indices (bits pos : UInt64) (width : fieldSize bits) (j : Nat) (h : j < 64) :
    let k := (64+j-count pos)%64
    let t := (64+j-count (pos+bits))%64
    (k < bits.toNat ∧ bits.toNat ≤ t) ∨ (bits.toNat ≤ k ∧ t = k-bits.toNat) := by
  obtain ⟨_,small,amt,_⟩ := sizes bits width
  have hp : count pos < 64 := Nat.mod_lt _ (by decide)
  dsimp only
  rw [add_count,amt]
  omega

/-- Concatenate two adjacent little-endian fields and rotate once.
    This applies even when the combined field straddles bit 63. -/
theorem join (bits lo hi pos : UInt64) (width : fieldSize bits) :
    left (field bits lo ||| (field bits hi <<< bits)) pos =
      (left (field bits lo) pos ||| left (field bits hi) (pos + bits)) ∧
    (left (field bits lo) pos &&& left (field bits hi) (pos + bits)) = 0 := by
  obtain ⟨hpos,small,amt,_⟩ := sizes bits width
  have bound : bits.toNat ≤ 64 := by omega
  constructor
  · apply eq_of_bits
    intro j h
    have hm : (64+j-count pos)%64 < 64 := Nat.mod_lt _ (by decide)
    simp only [bit_left _ _ h,bit_or,bit_leftShift _ _ hm,amt]
    rcases indices bits pos width j h with ⟨low,high⟩ | ⟨low,high⟩
    · simp [Nat.not_le.mpr low, Nat.not_lt.mpr high,bit_field _ _ _ hpos bound]
    · simp [low,high]
  · apply eq_of_bits
    intro j h
    simp only [bit_left _ _ h,bit_and,bit_field _ _ _ hpos bound]
    rcases indices bits pos width j h with ⟨_,high⟩ | ⟨low,_⟩
    · simp [Nat.not_lt.mpr high,bit]
    · simp [Nat.not_lt.mpr low,bit]

/-- Each doubling preserves the update even for a nonzero accumulator
    and for further words with overlapping positions. -/
theorem fold_pair (op : Combine) (packs : op.packsFlags) (initial bits lo hi pos : UInt64)
    (width : fieldSize bits) :
    op.eval (op.eval initial (left (field bits lo) pos)) (left (field bits hi) (pos + bits)) =
      op.eval initial (left (field bits lo ||| (field bits hi <<< bits)) pos) := by
  obtain ⟨same,apart⟩ := join bits lo hi pos width
  rw [same]
  let a := left (field bits lo) pos
  let b := left (field bits hi) (pos + bits)
  have h : ([a,b] : List UInt64).Pairwise (fun x y => x &&& y = 0) := by
    simpa [a,b] using apart
  simpa [a,b] using Combine.disjoint_pack op packs [a,b] initial h



/-- A little-endian store of the rotated low fields writes the same
    bytes as two successive half-width stores. -/
theorem store_pair (bits word pos : UInt64) (width : fieldSize bits) :
    field (bits * 2) (right word pos) =
      (field bits (right word pos) ||| (field bits (right word (pos + bits)) <<< bits)) := by
  obtain ⟨hpos,small,amt,twice⟩ := sizes bits width
  have bound : bits.toNat ≤ 64 := by omega
  have hpos2 : 0 < (bits*2).toNat := by omega
  have bound2 : (bits*2).toNat ≤ 64 := by omega
  apply eq_of_bits
  intro j h
  have hm : j-bits.toNat < 64 := by omega
  simp only [bit_field _ _ _ hpos2 bound2,bit_field _ _ _ hpos bound,
    bit_or,bit_leftShift _ _ h,amt,twice,bit_right _ _ h,bit_right _ _ hm]
  by_cases low : j < bits.toNat
  · simp [low,Nat.not_le.mpr low,show j < 2 * bits.toNat by omega]
  · have same : ((count (pos+bits) + (j - bits.toNat))%64) = ((count pos + j)%64) := by
      rw [add_count,amt]
      omega
    have cap : (j - bits.toNat < bits.toNat) = (j < 2 * bits.toNat) := propext (by omega)
    simp [low,Nat.le_of_not_gt low,same,cap]

/-- Each selected suffix starts after all larger pieces, and the next
    suffix begins where this one ends. -/
theorem suffix (n k : Nat) (width : k = 1 ∨ k = 2 ∨ k = 4) :
    n / (2*k) * (2*k) + (if k ≤ n % (2*k) then k else 0) = n / k * k ∧ n / k * k ≤ n := by
  rcases width with rfl | rfl | rfl <;> split <;> omega

end Vive.Core.Loops.Lanes.PackedWord
