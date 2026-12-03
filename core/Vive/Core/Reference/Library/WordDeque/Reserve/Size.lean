-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Scalar
import Vive.Core.Reference.Library.WordDeque.Arithmetic

/-! Deque growth starts at four, doubles and saturates at 2^63.
    Starting from any capacity, at most 64 such rounds suffice
    to reach any representable ring size. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Reserve
open Adapter

def top := 2^63
def half := 2^62
def bigger (cap : Nat) := if cap = 0 then 4 else min (cap+cap) top

theorem first : bigger 0 = 4 := rfl
theorem below (n : Nat) : bigger n ≤ top := by unfold bigger top; split <;> omega
theorem increases (le : n < top) : n < bigger n := by unfold bigger; split <;> omega
theorem two (nz : n ≠ 0) (small : n ≤ half) : bigger n = n+n := by
  unfold bigger half top at *
  rw [if_neg nz,Nat.min_eq_left (by omega)]
theorem saturates (large : half < n) : bigger n = top := by
  unfold bigger half top at *
  rw [if_neg (by omega),Nat.min_eq_right (by omega)]
theorem at_max : bigger top = top := saturates (by decide)
theorem fits (h : n ≤ top) : n < 2^64 := by unfold top at h; omega

def climb (need width : Nat) : Nat → Nat
  | 0 => width
  | i+1 => if need ≤ width then width else climb need (bigger width) i

def threshold : Nat → Nat | 0 => 0 | i+1 => 2^i
theorem reached (i : Nat) (before : i < 64) (band : threshold i ≤ width) :
    threshold (i+1) ≤ bigger width := by
  cases i with
  | zero =>
    change 1 ≤ bigger width
    unfold bigger top; split <;> omega
  | succ i =>
    have le : 2^(i+1) ≤ top := Nat.pow_le_pow_of_le (by decide) (by omega)
    have small : 0 < 2^i := Nat.two_pow_pos i
    change 2^i ≤ width at band
    change 2^(i+1) ≤ bigger width
    simp only [bigger,if_neg (show width ≠ 0 by omega)]
    rw [Nat.pow_succ] at le ⊢
    omega

theorem stops (h : need ≤ width) : climb need width n = width := by cases n <;> simp [climb,h]

structure Level (r : Nat) where
  width : Nat
  depth : Nat
  range : depth ≤ 64
  floor : threshold depth ≤ width
  top_ : width ≤ top
  bound : r ≤ top

namespace Level
variable {n : Nat}
def begin_ (width : Nat) (ok : width ≤ top) (bound : n ≤ top) : Level n :=
  ⟨width,0,by decide,Nat.zero_le _,ok,bound⟩
def more (x : Level n) := x.width < n
instance (x : Level n) : Decidable x.more := inferInstanceAs (Decidable (_ < _))
def count (x : Level n) := 64-x.depth
def final (x : Level n) := climb n x.width x.count

theorem room (x : Level n) (h : x.more) : x.depth < 64 := by
  have low := x.floor
  have high := x.range
  have ok := x.bound
  by_cases done : x.depth = 64
  · rw [done] at low; change top ≤ _ at low
    unfold more at h; omega
  · omega

def next (x : Level n) (h : x.more) : Level n :=
  ⟨bigger x.width,x.depth+1,x.room h,reached _ (x.room h) x.floor,below _,x.bound⟩
theorem next_count (x : Level n) (h : x.more) : (x.next h).count+1 = x.count := by
  have := x.room h; simp only [next,count]; omega
theorem final_step (x : Level n) (h : x.more) : x.final = (x.next h).final := by
  unfold final
  rw [←x.next_count h,climb,if_neg (Nat.not_le.mpr h)]; rfl
theorem final_stop (x : Level n) (h : ¬x.more) : x.final = x.width := stops (Nat.le_of_not_gt h)

theorem capacity (x : Level n) : n ≤ x.final ∧ x.final ≤ top := by
  by_cases h : x.more
  · rw [x.final_step h]; exact (x.next h).capacity
  · rw [x.final_stop h]; exact ⟨Nat.le_of_not_gt h,x.top_⟩
termination_by x.count
decreasing_by have := x.next_count h; omega

end Level

def choose (exact : Bool) (cap need : Nat) := if exact then need else climb need cap 64
theorem enough (exact : Bool) (old : cap ≤ top) (needed : n ≤ top) :
    n ≤ choose exact cap n ∧ choose exact cap n ≤ top := by
  cases exact
  · exact (Level.begin_ cap old needed).capacity
  · exact ⟨Nat.le_refl _,needed⟩

end Reserve

end Vive.Core.Reference.Library.WordDeque
