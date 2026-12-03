-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

/-! Word keys use a bijective placement digest. Its high product gives a home
    bucket, and probes walk the backing in increasing cyclic order. -/
namespace Vive.Core.Reference.Library.WordMap

def room (n : Nat) := n - n / 4

def Layout (n : Nat) := n = 0 ∨ ∃ b : Nat, n = 2^b ∧ 8 ≤ n ∧ n < 2^64

theorem Layout.fits (ok : Layout n) : n < 2^64 := by rcases ok with e | ⟨_,_,_,h⟩ <;> omega

theorem Layout.spare (ok : Layout n) (ne : n ≠ 0) : room n < n := by
  rcases ok with e | ⟨_,_,h,_⟩
  · contradiction
  · unfold room; omega

def mask (n : Nat) := n.toUInt64 - 1

def digest (key : UInt64) := 11400714819323198485 * key

theorem digest_op (key : UInt64) : key * 11400714819323198485 = digest key := UInt64.mul_comm ..

/-- The odd multiplier has a multiplicative inverse modulo 2^64. -/
theorem digest_eq (a b : UInt64) : digest a = digest b ↔ a = b := by
  constructor
  · intro h
    have e := congrArg (· * (17428512612931826493 : UInt64)) h
    have inv : (11400714819323198485 : UInt64) * 17428512612931826493 = 1 := by decide
    simpa only [←digest_op,UInt64.mul_assoc,inv,UInt64.mul_one] using e
  · rintro rfl; rfl

/-- Fibonacci hashing maps the unsigned product into [0,n). -/
def home (n : Nat) (key : UInt64) := (digest key).toNat * n / 2^64

@[simp] theorem home_zero (k : UInt64) : home 0 k = 0 := by simp [home]

theorem home_lt (k : UInt64) (nz : 0 < n) : home n k < n := by
  apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
  rw [Nat.mul_comm n]
  exact Nat.mul_lt_mul_of_pos_right (digest k).toNat_lt nz

theorem home_op (fit : n < 2^64) (k : UInt64) :
    IR.Bin.mulHi.eval (digest k) (mask n + 1) = (home n k).toUInt64 := by
  simp only [mask,UInt64.sub_add_cancel,IR.Bin.eval,UInt64.toNat_ofNat_of_lt' fit]
  rfl

theorem room_op (fit : n < 2^64) :
    n.toUInt64 - (n.toUInt64 >>> (2 : UInt64)) = (room n).toUInt64 := by
  have shift : (n.toUInt64 >>> 2) = (n / 4).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight,UInt64.toNat_ofNat_of_lt' fit,UInt64.toNat_ofNat_of_lt' (show n/4 < 2^64 by omega)]
    simp [Nat.shiftRight_eq_div_pow]
  rw [shift]
  exact (UInt64.ofNat_sub (show n/4 ≤ n by omega)).symm

def next (n i : Nat) := if i+1 = n then 0 else i+1

theorem next_op (ok : Layout n) (lt : i < n) :
    ((i.toUInt64 + 1) &&& mask n) = (next n i).toUInt64 := by
  rcases ok with e | ⟨b,e,large,fit⟩
  · omega
  have inc : i.toUInt64 + 1 = (i+1).toUInt64 := (UInt64.ofNat_add ..).symm
  have dec : mask n = (n-1).toUInt64 := (UInt64.ofNat_sub (show 1 ≤ n by omega)).symm
  have inside : next n i < 2^64 := by unfold next; split <;> omega
  apply UInt64.toNat_inj.mp
  rw [inc,dec,UInt64.toNat_and,UInt64.toNat_ofNat_of_lt' (show i+1 < 2^64 by omega),
    UInt64.toNat_ofNat_of_lt' (show n-1 < 2^64 by omega),UInt64.toNat_ofNat_of_lt' inside]
  have band : (i+1) &&& (n-1) = (i+1) % n := by rw [e,Nat.and_two_pow_sub_one_eq_mod]
  rw [band,next]
  split
  · rename_i eq; rw [eq,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Distances and positions for a single circuit of a table. -/
def distance (n a b : Nat) := if a ≤ b then b-a else n+b-a
def after (n a d : Nat) := if a+d < n then a+d else a+d-n

theorem distance_lt (aok : a < n) (bok : b < n) : distance n a b < n := by
  unfold distance; split <;> omega

theorem after_lt (aok : a < n) (dok : d < n) : after n a d < n := by
  unfold after; split <;> omega

theorem after_distance (aok : a < n) (bok : b < n) : after n a (distance n a b) = b := by
  unfold after distance
  split <;> split <;> omega

theorem distance_after (aok : a < n) (dok : d < n) : distance n a (after n a d) = d := by
  unfold distance after
  split <;> split <;> omega

theorem after_succ (aok : a < n) (dok : d+1 < n) :
    next n (after n a d) = after n a (d+1) := by
  unfold next after
  split <;> split <;> split <;> omega

end Vive.Core.Reference.Library.WordMap
