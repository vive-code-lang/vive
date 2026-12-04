-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Views.Check

/-! A checked substring accepts exactly ordered scalar endpoints.
    A split returns two validated views that meet at the cut. -/
namespace Vive.Core.Reference.Library.UTF8

namespace Views

open Collection
open Plan (left right pos)
open Adapter (Diagram)
variable {f : Form} {r : Input} (v : Fits f r)
local notation "lo" => (index r Plan.low)
local notation "hi" => (index r Plan.high)
def location (r : Input) (offset : Nat) := index r left+offset
def pieces (r : Input) (i : Nat) := [token (index r left) (location r i),token (location r i) (index r right)]
include v
theorem split : (Plan.split f).spec r =
    Laws.observed r (Plan.args f++[bits pos]) 2
      (if accepted f r (index r pos) then some (pieces r (index r pos)) else none) := by
  unfold Plan.split
  rw [Laws.read]
  simp only [Diagram.eval,Laws.le,v.size,decide_eq_true_eq]
  by_cases h : index r pos≤count r
  · rw [if_pos h]
    have e := point (i:=pos) v h
    unfold eval at e
    rw [e]; split <;> simp [yes,no,Diagram.eval,pieces,location,v.absolute h]
  · simp [h,no,Diagram.eval,accepted]
private theorem rightReady (top : hi≤count r) (start : accepted f r lo) (y) :
    eval r (Plan.rightOK f y)=eval r (if accepted f r hi then y else no) := by
  have test := point (i:=Plan.high) v top y no
  unfold Plan.rightOK
  split
  · exact test
  simp only [eval,Diagram.eval,Laws.eq,v.size,decide_eq_true_eq]
  by_cases edge : hi=count r
  · simp [edge,v.high]
  by_cases eq : hi=lo
  · rw [if_neg edge,if_pos eq,if_pos (eq.symm ▸ start)]
  · rw [if_neg edge,if_neg eq]; exact test
private theorem bothReady (le : lo≤hi) (top : hi≤count r) (y) :
    eval r (Plan.both f y)=eval r (if accepted f r lo ∧ accepted f r hi then y else no) := by
  have test : eval r (Plan.boundary f (Plan.absolute Plan.low) (Plan.rightOK f y) no) =
      eval r (if accepted f r lo ∧ accepted f r hi then y else no) := by
    rw [point v (Nat.le_trans le top)]
    by_cases ok : accepted f r lo
    · simp [ok,rightReady v top ok]
    · simp [ok]
  unfold Plan.both
  split
  · exact test
  simp only [eval,Diagram.eval,Laws.eq,v.size,Laws.atZero,decide_eq_true_eq]
  by_cases z : lo=0
  · have ok : accepted f r lo := z.symm ▸ v.low
    rw [if_pos z]
    simp only [ok,true_and]
    exact rightReady v top ok y
  by_cases eq : lo=count r
  · rw [if_neg z,if_pos eq]
    simp [eq,show hi=count r by omega,v.high]
  · rw [if_neg z,if_neg eq]; exact test

omit v
def admits (f : Form) (r : Input) (i j : Nat) := i≤j ∧ accepted f r i ∧ accepted f r j
instance (f r i j) : Decidable (admits f r i j) := inferInstanceAs (Decidable (_ ∧ _))
def interval (r : Input) (i j) := token (location r i) (location r j)
include v
theorem sub : (Plan.sub f).spec r =
    Laws.observed r (Plan.args f++[bits Plan.low,bits Plan.high]) 1
      (if admits f r lo hi then some [interval r lo hi] else none) := by
  unfold Plan.sub
  rw [Laws.read]
  simp only [Diagram.eval,Laws.le,v.size,decide_eq_true_eq]
  by_cases le : lo≤hi
  · by_cases top : hi≤count r
    · rw [if_pos le,if_pos top]
      have e := bothReady v le top
      unfold eval at e
      rw [e]
      simp only [admits,le,true_and]
      split <;> simp [yes,no,Diagram.eval,interval,location,v.absolute top,v.absolute (Nat.le_trans le top)]
    · simp [top,no,Diagram.eval,admits,accepted]
  · simp [le,no,Diagram.eval,admits]
theorem Fits.substring (g : valid f r) (a : admits f r i j) : Clean (next (sequence f r) i) (j-i) :=
  (v.clean g).part ((v.boundary _).mp a.2.1) ((v.boundary _).mp a.2.2) a.1

end Views

end Vive.Core.Reference.Library.UTF8
