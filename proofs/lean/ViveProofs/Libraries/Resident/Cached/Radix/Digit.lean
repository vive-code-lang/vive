-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Radix.Scatter

namespace ViveProofs.Libraries.Resident.Cached.Radix

open Stable

abbrev Words := Nat → UInt64

def byte (shift : Nat) (w : UInt64) := ((w >>> shift.toUInt64) &&& 255).toNat

theorem byte_eq (h : shift < 64) : byte shift w = w.toNat / 2^shift % 256 := by
  have fits : shift < UInt64.size := by unfold UInt64.size; omega
  rw [byte,UInt64.toNat_and,show (255 : UInt64).toNat = 2^8-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  simp [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,UInt64.toNat_ofNat_of_lt' fits,Nat.mod_eq_of_lt h]

theorem byte_bound (h : shift < 64) : byte shift w < 256 := by
  rw [byte_eq h]; omega

def part (xs : Words) (shift i : Nat) := (xs i).toNat % 2^shift
def digit (xs : Words) (shift i : Nat) := byte shift (xs i)

theorem next (h : shift < 64) : Extends (part xs shift) (digit xs shift) (part xs (shift+8)) := by
  have quotient (i) : part xs (shift+8) i / 2^shift = digit xs shift i := by
    rw [part,Nat.pow_add,Nat.mod_mul_right_div_self,digit,byte_eq h]
  have growth (i) : part xs (shift+8) i = part xs shift i + 2^shift * digit xs shift i := by
    rw [part,Nat.pow_add,Nat.mod_mul,digit,byte_eq h]
    rfl
  constructor
  · intro i j less
    apply Nat.lt_of_not_ge
    intro bad
    have le : part xs (shift+8) j / 2^shift ≤ part xs (shift+8) i / 2^shift :=
      (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).2 (Nat.le_trans (Nat.div_mul_le_self ..) bad)
    rw [quotient,quotient] at le
    omega
  · intro i j equal order
    unfold Before at *
    rw [growth i,growth j,equal]
    omega

theorem initial (xs : Words) (n) : Ranked (part xs 0) n id :=
  ⟨⟨fun _ h => h,fun _ _ _ _ h => h⟩,fun _ _ h _ => .inr ⟨by simp [part,Nat.mod_one],h⟩⟩

theorem complete (r : Ranked (part xs 64) n src) : Ranked (fun i => (xs i).toNat) n src := by
  have full : part xs 64 = fun i => (xs i).toNat := by
    funext i
    exact Nat.mod_eq_of_lt (xs i).toNat_lt
  rwa [full] at r

def variation (xs : Words) : Nat → UInt64
  | 0 => 0
  | i+1 => variation xs i ||| (xs i ^^^ xs 0)

private theorem byte_or (s a b) : byte s (a ||| b) = byte s a ||| byte s b := by
  simp only [byte,UInt64.toNat_and,UInt64.toNat_shiftRight,UInt64.toNat_or,Nat.shiftRight_or_distrib]
  rw [Nat.and_comm,Nat.and_or_distrib_left]
  simp only [Nat.and_comm]

private theorem byte_xor (s a b) : byte s (a ^^^ b) = byte s a ^^^ byte s b := by
  simp only [byte,UInt64.toNat_and,UInt64.toNat_shiftRight,UInt64.toNat_xor,Nat.shiftRight_xor_distrib,
    Nat.and_xor_distrib_right]

private theorem zero_or {a b : Nat} (h : a ||| b = 0) : a = 0 ∧ b = 0 := by
  have bit (i) := congrArg (fun w : Nat => w.testBit i) h
  simp at bit
  constructor
  · exact Nat.eq_of_testBit_eq (fun i => by simpa using (bit i).1)
  · exact Nat.eq_of_testBit_eq (fun i => by simpa using (bit i).2)

private theorem zero_xor {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  simpa [Nat.xor_assoc] using congrArg (fun t => t ^^^ b) h

/-- The physical test skips a pass exactly when the digit is constant. -/
theorem skip_iff : byte shift (variation xs n) = 0 ↔ ∀ i, i < n → digit xs shift i = digit xs shift 0 := by
  induction n with
  | zero => simp [variation,byte]
  | succ n ih =>
    rw [variation,byte_or,byte_xor]
    constructor
    · intro h i low
      obtain ⟨old,here⟩ := zero_or h
      by_cases last : i = n
      · subst i; exact zero_xor here
      · exact ih.mp old i (by omega)
    · intro h
      have old := ih.mpr (fun i low => h i (by omega))
      have here := h n (by omega)
      unfold digit at here
      simp [old,here]

end ViveProofs.Libraries.Resident.Cached.Radix
