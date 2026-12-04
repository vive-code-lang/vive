-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Plan

/-! Arithmetic in the statement guard. The interval test subtracts
only after checking the lower bound. A relative disjunct accelerates
two comparisons while preserving every absolute out-of-range refusal. -/
namespace Vive.C.Exchange
open Scalar (Place Expr)

abbrev WordStore := Place → Option UInt64

def word (s : WordStore) : Expr → Option UInt64
  | .load (.outer p) => s p
  | .cast .u64 x => word s x
  | .literal .u64 n | .literal .int n => if 0 ≤ n ∧ n < 2^64 then some n.toNat.toUInt64 else none
  | .binary .sub a b => do return (← word s a) - (← word s b)
  | .binary .add a b => do return (← word s a) + (← word s b)
  | _ => none

def test (s : WordStore) : Expr → Option Bool
  | .binary .lt a b => do return decide ((← word s a) < (← word s b))
  | .binary .le a b => do return decide ((← word s a) ≤ (← word s b))
  | .andAlso a b => do if ← test s a then test s b else some false
  | .orElse a b => do if ← test s a then some true else test s b
  | _ => none

structure Directory where
  cap : Nat
  used : Nat → Bool

def Directory.has (d : Directory) (i : Nat) := i < d.cap && d.used i

abbrev Presence := Place → Directory

def Condition.eval (s : WordStore) (live : Presence) : Condition → Option Bool
  | .compare cmp => test s cmp
  | .present "vv_slots_has" p i => do return (live p).has (← word s i).toNat
  | _ => none

abbrev Reads (s : WordStore) (e : Expr) (x : UInt64) := word s e = some x

variable {s : WordStore} {x y k : UInt64}

theorem below (a : Reads s u x) (b : Reads s v y) :
    test s (lt u v) = some (decide (x.toNat < y.toNat)) := by
  simp [test,lt,a,b,UInt64.lt_iff_toNat_lt]

theorem through (a : Reads s u x) (b : Reads s v y) :
    test s (le u v) = some (decide (x.toNat ≤ y.toNat)) := by
  simp [test,le,a,b,UInt64.le_iff_toNat_le]

theorem difference (a : Reads s u x) (b : Reads s v y) : Reads s (sub u v) (x-y) := by simp [Reads,word,sub,a,b]

theorem both (a : test s u = some x_) (b : test s v = some y_) :
    test s (.andAlso u v) = some (x_ && y_) := by cases x_ <;> simp [test,a,b]

theorem either (a : test s u = some x_) (b : test s v = some y_) :
    test s (.orElse u v) = some (x_ || y_) := by cases x_ <;> simp [test,a,b]

theorem subtract_le (ok : y.toNat ≤ x.toNat) : (x-y).toNat = x.toNat-y.toNat := by
  have h : y ≤ x := UInt64.le_iff_toNat_le.mpr ok
  exact UInt64.toNat_sub_of_le _ _ h

theorem range (len_ : Reads s limit_ n) (left : Reads s a x) (width : Reads s b k) :
    test s (rangeTest limit_ a b) = some (decide (x.toNat+k.toNat ≤ n.toNat)) := by
  rw [rangeTest,both (through left len_) (through width (difference len_ left))]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  by_cases within : x.toNat ≤ n.toNat
  · rw [subtract_le within]
    omega
  · omega

theorem relative {a : UInt64} (inside : a.toNat + k.toNat ≤ n) (bound : (x-a).toNat < k.toNat) : x.toNat < n := by
  by_cases fits : a.toNat ≤ x.toNat
  · rw [subtract_le fits] at bound; omega
  · omega

def Defined (s : WordStore) : Anchor → Prop
  | none => True
  | some (a,b) => ∃ start count, Reads s a start ∧ Reads s b count

theorem pair (extent : Reads s l n) (left : Reads s i x) (right : Reads s j y) (known : Defined s anchor) :
    test s (swapTest l i j anchor) = some (decide (x.toNat < n.toNat ∧ y.toNat < n.toNat)) := by
  have plain := both (below left extent) (below right extent)
  cases anchor with
  | none => simpa [swapTest] using plain
  | some r =>
    obtain ⟨base,size⟩ := r
    obtain ⟨a,b,at_,span⟩ := known
    have fast := both (both (range extent at_ span) (below (difference left at_) span)) (below (difference right at_) span)
    rw [swapTest,either fast plain]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro (⟨⟨room,u⟩,v⟩ | h)
      · exact ⟨relative room u,relative room v⟩
      · exact h
    · exact Or.inr

end Vive.C.Exchange
