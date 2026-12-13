-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Mask.Leads

/-! Two biases select C2 through F4 without carries between octets.
    In a wide lead, bits from the next octet select a forbidden nibble.
    The final addition marks precisely the differing nibbles. -/
namespace Vive.Core.Reference.Library.UTF8.Mask
open Bytes.Lanes (flag lane bit mark fill NoCarry)
variable {w : UInt64} {i : Nat}

private def leadTest (b : UInt8) :=
  let low := b &&& 127
  low.toNat < 128 ∧ (192 ≤ b.toNat → mark ((low+62) ^^^ (low+11)) → 194 ≤ b.toNat ∧ b.toNat ≤ 244)
private instance (b) : Decidable (leadTest b) := by unfold leadTest; infer_instance
set_option maxRecDepth 2048 in
private theorem leadByte (b) : leadTest b := Bytes.Lanes.byByte (P := leadTest) (by decide +kernel) b

private theorem lowCarry (w : UInt64) (b : UInt8) (small : b.toNat ≤ 128) :
    NoCarry (lane (w &&& Bytes.Lanes.low)) (lane (fill b)) 8 := by
  intro j hj
  rw [Bytes.Lanes.band, Bytes.Lanes.lowAt hj, Bytes.Lanes.repeated _ hj]
  have t := (leadByte (lane w j)).1
  omega

theorem bounds (h : allowed w = two w) (lt : i < 8) (s : starts w i) :
    194 ≤ val w i ∧ val w i ≤ 244 := by
  have e := congrArg (fun v => flag v i) h
  change 192 ≤ val w i at s
  simp only [allowed, Bytes.Lanes.flag_and, twoFlag, decide_eq_true s, Bool.and_true] at e
  rw [flag, Bytes.Lanes.bxor, Bytes.Lanes.add (lowCarry w 62 (by decide)) lt,
    Bytes.Lanes.add (lowCarry w 11 (by decide)) lt, Bytes.Lanes.band, Bytes.Lanes.lowAt lt,
    Bytes.Lanes.repeated _ lt, Bytes.Lanes.repeated _ lt] at e
  exact (leadByte _).2 s e

private theorem shiftBit (x s : UInt64) (lt : i < 8) (small : s.toNat < 8) (bitLt : j < 8) :
    bit (lane (x >>> s) i) j = x.toBitVec.getLsbD (s.toNat + (8*i+j)) := by
  rw [Bytes.Lanes.lane_bit _ lt bitLt]
  simp only [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, BitVec.toNat_umod]
  change x.toBitVec.getLsbD (s.toNat % 64 + (8*i+j)) = _
  rw [Nat.mod_eq_of_lt (by omega : s.toNat < 64)]

private theorem highBit (k : Nat) (off : k % 8 ≠ 7) :
    Bytes.Lanes.high.toBitVec.getLsbD k = false := by
  by_cases inside : k<64
  · exact (show ∀ j : Fin 64, j.val%8 ≠ 7 → Bytes.Lanes.high.toBitVec.getLsbD j = false
      by decide +kernel) ⟨k,inside⟩ off
  · exact BitVec.getLsbD_ge _ _ (by omega)

/-- Shifting a high-bit marker by fewer than eight bits keeps it in
    the same lane. Neighboring lanes have no low bits to shift in. -/
private theorem shiftMark (x s : UInt64) (msb : x &&& Bytes.Lanes.high = x)
    (lt : i < 8) (small : s.toNat < 8) :
    lane (x >>> s) i = if flag x i then lane (Bytes.Lanes.high >>> s) i else 0 := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  change bit (lane (x >>> s) i) j = bit _ j
  rw [shiftBit x s lt small hj]
  let k := s.toNat + (8*i+j)
  have e : x.toBitVec.getLsbD k = (flag x i && Bytes.Lanes.high.toBitVec.getLsbD k) := by
    have hm := congrArg (fun z : UInt64 => z.toBitVec.getLsbD k) msb
    simp only [UInt64.toBitVec_and,BitVec.getLsbD_and] at hm
    rw [← hm]
    by_cases selected : k%8 = 7
    · rw [show k=8*i+7 by unfold k at *; omega, flag, Bytes.Lanes.mask, Bytes.Lanes.lane_bit x lt (by decide)]
    · simp [highBit k selected]
  rw [e]
  cases h : flag x i
  · simp [bit]
  · exact (shiftBit _ _ lt small hj).symm

private theorem keepHigh (x y : UInt64) (msb : x &&& Bytes.Lanes.high = x) :
    (x &&& y) &&& Bytes.Lanes.high = x &&& y := by
  rw [UInt64.and_assoc, UInt64.and_comm y, ← UInt64.and_assoc, msb]

private theorem leadHigh (w : UInt64) : upperLead w &&& Bytes.Lanes.high = upperLead w := by
  unfold upperLead three two highs
  apply keepHigh; apply keepHigh; apply keepHigh
  rw [UInt64.and_assoc, UInt64.and_self]

private theorem threeHigh (w : UInt64) : upperThree w &&& Bytes.Lanes.high = upperThree w :=
  keepHigh _ _ (leadHigh w)

private theorem forbiddenLane (w : UInt64) (lt : i < 8) :
    lane (forbidden w) i = if flag (upperLead w) i then (if flag (four w) i then 4 else 13) else 0 := by
  rw [forbidden, Bytes.Lanes.bor, Bytes.Lanes.bor,
    shiftMark _ _ (leadHigh w) lt (by decide), shiftMark _ _ (threeHigh w) lt (by decide),
    shiftMark _ _ (threeHigh w) lt (by decide),
    show Bytes.Lanes.high >>> 5 = fill 4 by decide +kernel,
    show Bytes.Lanes.high >>> 4 = fill 8 by decide +kernel,
    show Bytes.Lanes.high >>> 7 = fill 1 by decide +kernel]
  have all : flag Endian.maxWord i = true := by rw [flag,Bytes.Lanes.maxAt lt]; rfl
  simp only [Bytes.Lanes.repeated _ lt, upperThree, Bytes.Lanes.flag_and, Bytes.Lanes.flag_xor, all]
  cases flag (upperLead w) i <;> cases flag (four w) i <;> rfl

/-- The mismatch uses only low bits. Adding 127 tests for a nonzero
    mismatch without carrying into the next byte. -/
private theorem lowDifference (w : UInt64) :
    NoCarry (lane (difference w)) (lane Bytes.Lanes.low) 8 := by
  intro j hj
  have clear : mark (lane (difference w) j) = false := by
    rw [difference, Bytes.Lanes.bxor, Bytes.Lanes.band, Bytes.Lanes.repeated _ hj,
      forbiddenLane w hj, Bytes.Lanes.mark_xor, Bytes.Lanes.mark_and]
    have unmarked : mark 15 = false := rfl
    rw [unmarked, Bool.and_false, Bool.false_xor]
    split <;> first | rfl | split <;> rfl
  rw [Bytes.Lanes.mark_eq, decide_eq_false_iff_not] at clear
  rw [Bytes.Lanes.lowAt hj]
  change _ + 127 < 256
  omega

private theorem passes (h : eligible w = three w) (lt : i < 8) (wide : 224 ≤ val w i) :
    (lane w i &&& 15) ≠ lane (forbidden w) i := by
  intro same
  have e := congrArg (fun v => flag v i) h
  simp only [eligible, Bytes.Lanes.flag_and, threeFlag, decide_eq_true wide, Bool.and_true] at e
  rw [flag, Bytes.Lanes.add (lowDifference w) lt, Bytes.Lanes.lowAt lt, difference,
      Bytes.Lanes.bxor, Bytes.Lanes.band, Bytes.Lanes.repeated _ lt, same, UInt8.xor_self] at e
  contradiction

/-- The stream is big-endian. A continuation at lane i supplies
    the exceptional range test for the lead in lane i+1. -/
private theorem nextFlag (x : UInt64) (lt : i+1 < 8) : flag (x <<< 8) (i+1) = flag x i := by
  change mark (lane (Bytes.Lanes.forward x 1) (i+1)) = _
  rw [Bytes.Lanes.up _ lt (by decide)]
  simp [flag]

private def continuationBits (b : UInt8) := continuation b.toNat →
  bit b 5 = decide (160 ≤ b.toNat) ∧ (bit b 5 || bit b 4) = decide (144 ≤ b.toNat)
private instance (b) : Decidable (continuationBits b) := by unfold continuationBits; infer_instance
set_option maxRecDepth 2048 in
private theorem cutoffs (b : UInt8) : continuationBits b := Bytes.Lanes.byByte (P := continuationBits) (by decide +kernel) b

private def banned (a b : Nat) :=
  if 240 ≤ a then (if 144 ≤ b then 4 else 0) else if 160 ≤ b then 13 else 0

private theorem excluded (lt : i+1 < 8) (wide : 224 ≤ val w (i+1)) (cont : continuation (val w i)) :
    (lane (forbidden w) (i+1)).toNat = banned (val w (i+1)) (val w i) := by
  rw [forbiddenLane w lt, upperLead, Bytes.Lanes.flag_and, Bytes.Lanes.flag_or, Bytes.Lanes.flag_and,
      nextFlag _ lt, nextFlag _ lt, shifted2 (by omega), shifted3 (by omega), threeFlag, fourFlag]
  obtain ⟨one,two⟩ := cutoffs (lane w i) cont
  by_cases four : 240 ≤ val w (i+1)
  · simp only [decide_eq_true wide, decide_eq_true four, Bool.and_true, Bool.true_and, two,
      banned, if_pos four]
    by_cases p : 144 ≤ (lane w i).toNat <;> simp [val,p]
  · simp only [decide_eq_true wide, decide_eq_false four, Bool.and_false, Bool.true_and, Bool.or_false, one,
      banned, if_neg four]
    by_cases p : 160 ≤ (lane w i).toNat <;> simp [val,p]

private theorem firstRange (a b : Nat) (cont : continuation b)
    (distinct : 224 ≤ a → a % 16 ≠ banned a b) : first a b := by
  have cases_ : a=224 ∨ a=237 ∨ a=240 ∨ a=244 ∨ (a≠224 ∧ a≠237 ∧ a≠240 ∧ a≠244) := by omega
  rcases cases_ with rfl | rfl | rfl | rfl | ⟨_,_,_,_⟩ <;>
    simp_all [first,low,high,banned,continuation] <;> split at distinct <;> omega

theorem second (h : three w = 0 ∨ eligible w = three w) (lt : i+1 < 8) (cont : continuation (val w i)) :
    first (val w (i+1)) (val w i) := by
  apply firstRange _ _ cont
  intro wide
  rcases h with narrow | h
  · have e := congrArg (fun x => flag x (i+1)) narrow
    simp [threeFlag, wide] at e
  · have p := passes h lt wide
    rw [ne_eq, ←UInt8.toNat_inj, UInt8.toNat_and, excluded lt wide cont] at p
    exact (Nat.and_two_pow_sub_one_eq_mod _ 4) ▸ p

end Vive.Core.Reference.Library.UTF8.Mask
