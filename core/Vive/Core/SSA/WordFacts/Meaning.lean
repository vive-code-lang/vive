-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Mask

/-! Interpretation of unsigned intervals and per-bit information.
    At each bit, zeros and ones are implications about the same
    concrete word. -/
namespace Vive.Core.SSA.WordFacts

variable {x y z o : UInt64} {i : Nat} {a b : Known}

theorem bit_not (x : UInt64) (i : Nat) : bit (~~~x) i = (decide (i < 64) && !bit x i) := by
  change (~~~x).toBitVec.getLsbD i = _
  rw [UInt64.toBitVec_not,BitVec.getLsbD_not]
  rfl

theorem bit_or (x y : UInt64) (i : Nat) : bit (x ||| y) i = (bit x i || bit y i) := by
  rw [bit,UInt64.toNat_or,Nat.testBit_or]

theorem bit_and (x y : UInt64) (i : Nat) : bit (x &&& y) i = (bit x i && bit y i) := by
  rw [bit,UInt64.toNat_and,Nat.testBit_and]

theorem bit_xor (x y : UInt64) (i : Nat) : bit (x ^^^ y) i = Bool.xor (bit x i) (bit y i) := by
  rw [bit,UInt64.toNat_xor,Nat.testBit_xor]

theorem bit_in (v : bit x i) : i < 64 := BitVec.lt_of_getLsbD (x := x.toBitVec) v

structure Pattern (zeros ones x : UInt64) : Prop where
  clear : ∀ i, bit zeros i → bit x i = false
  set : ∀ i, bit ones i → bit x i

structure Matches (a : Known) (x : UInt64) : Prop where
  lower : a.low ≤ x
  upper : x ≤ a.high
  bits : Pattern a.zeros a.ones x

private theorem bit_zero : bit 0 i = false := Nat.zero_testBit i

/-- Either mask lets the reader recover the input on every meaningful bit. -/
theorem recover_masked_xor (word chosen other cap : UInt64) (small : word ≤ cap)
    (same : (chosen ^^^ other) &&& through cap = 0) :
    ((word ^^^ chosen) ^^^ other) &&& through cap = word := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  change bit _ i = bit word i
  have mask := congrArg (fun w : UInt64 => bit w i) same
  simp only [bit_and, bit_xor, bit_zero] at mask
  rw [bit_and, bit_xor, bit_xor]
  cases h : bit (through cap) i
  · have beyond : cap.toNat < 2 ^ i := Nat.lt_of_not_ge (by simp [←through_at, h])
    rw [show bit word i = false from Nat.testBit_lt_two_pow (Nat.lt_of_le_of_lt small beyond)]
    simp
  · rw [h, Bool.and_true] at mask
    simp [Bool.xor_assoc, mask]

theorem unknown (x : UInt64) : Matches {} x := by
  have fit := x.toNat_lt
  refine ⟨UInt64.zero_le,?_,?_,?_⟩
  · change x.toNat ≤ 2^64-1; omega
  · intro i h; change bit 0 i = true at h; rw [bit_zero] at h; contradiction
  · intro i h; change bit 0 i = true at h; rw [bit_zero] at h; contradiction

theorem exact_value (x : UInt64) : Matches (literal x) x := by
  refine ⟨UInt64.le_refl _,UInt64.le_refl _,?_,fun _ h => h⟩
  intro i h
  simp only [literal,bit_not,Bool.and_eq_true,Bool.not_eq_true'] at h
  exact h.2

theorem clear_upper (h : x ≤ y) (b : bit (~~~through y) i) : bit x i = false := by
  rw [bit_not,Bool.and_eq_true] at b
  exact Bool.eq_false_iff.mpr fun got => by simp [through_covers h got] at b

theorem within (lower : lo ≤ x) (upper : x ≤ hi) : Matches (interval lo hi) x :=
  ⟨lower,upper,fun _ => clear_upper upper,(unknown _).bits.set⟩

theorem named (h : Pattern z o x) : Matches (bitwise z o) x := by
  refine ⟨Nat.le_of_testBit h.set,?_,h⟩
  change x.toNat ≤ (~~~z).toNat
  apply Nat.le_of_testBit
  intro i v
  have no : bit z i = false := Bool.eq_false_iff.mpr fun at_ => by
    have := h.clear i at_
    change bit x i = true at v
    rw [this] at v
    contradiction
  change bit (~~~z) i = true
  simp [bit_not,no,bit_in v]

theorem exact_of_eq (h : Matches a x) (same : a.low = a.high) : x = a.low :=
  UInt64.le_antisymm (same.symm ▸ h.upper) h.lower

theorem min_nat (x y : UInt64) : (min x y).toNat = min x.toNat y.toNat := by
  change (if x ≤ y then x else y).toNat = _
  split <;> simp_all [UInt64.le_iff_toNat_le] <;> omega

theorem max_nat (x y : UInt64) : (max x y).toNat = max x.toNat y.toNat := by
  change (if x ≤ y then y else x).toNat = _
  split <;> simp_all [UInt64.le_iff_toNat_le] <;> omega

theorem joined_left (h : Matches a x) : Matches (a.join b) x := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Known.join,UInt64.le_iff_toNat_le,min_nat] using Nat.le_trans (Nat.min_le_left a.low.toNat b.low.toNat) h.lower
  · simpa only [Known.join,UInt64.le_iff_toNat_le,max_nat] using Nat.le_trans h.upper (Nat.le_max_left a.high.toNat b.high.toNat)
  · intro i h'; exact h.bits.clear i ((Bool.and_eq_true_iff.mp (bit_and .. ▸ h')).1)
  · intro i h'; exact h.bits.set i ((Bool.and_eq_true_iff.mp (bit_and .. ▸ h')).1)

theorem join_comm (a b : Known) : a.join b = b.join a := by
  simp [Known.join,←UInt64.toNat_inj,min_nat,max_nat,Nat.min_comm,Nat.max_comm,UInt64.and_comm]

theorem joined_right (h : Matches b x) : Matches (a.join b) x := by rw [join_comm]; exact joined_left h

end Vive.Core.SSA.WordFacts
