-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Allocation
import ViveProofs.Libraries.BTree.Model.Position

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

/-- Half-open interval of resident ranks. Crossed bounds yield
    an empty interval after joining the two independently sought sides. -/
structure Interval where
  lo : Nat
  hi : Nat

namespace Interval

def length (x : Interval) := x.hi - x.lo
abbrev live (x : Interval) := x.lo < x.hi
def rank (x : Interval) (back : Bool) := if back then x.hi-1 else x.lo
def pick (x : Interval) (back : Bool) : Option Nat := if x.live then some (x.rank back) else none
def cut (x : Interval) (back : Bool) := if back then x.hi else x.lo
def next (x : Interval) (back : Bool) : Interval :=
  if x.live then (if back then ⟨x.lo,x.hi-1⟩ else ⟨x.lo+1,x.hi⟩) else x

theorem length_next (x : Interval) (back : Bool) : (x.next back).length = x.length - 1 := by
  by_cases h : x.live <;> cases back <;> simp [next,h,length] <;> unfold live at h <;> omega

end Interval

def dir (back : Bool) : UInt64 := if back then 1 else 0
def ticket (v : Arena) (x : Interval) (back : Bool) := ((x.pick back).map (handle v.toStore)).getD 0

structure Paths where
  front : Tape
  back : Tape

def Paths.side (s : Paths) (back : Bool) := if back then s.back else s.front
def Paths.set (s : Paths) (back : Bool) (t : Tape) := if back then { s with back := t } else { s with front := t }
structure Paths.Same (u v : Paths) : Prop where
  front : u.front.path.Same v.front.path
  back : u.back.path.Same v.back.path

theorem Paths.Same.refl (s : Paths) : s.Same s := ⟨.refl _,.refl _⟩
theorem Paths.Same.trans (ab : Paths.Same a b) (bc : Paths.Same b c) : a.Same c :=
  ⟨ab.front.trans bc.front,ab.back.trans bc.back⟩

structure Ready (v : Arena) (x : Interval) (s : Paths) : Prop where
  lower : x.lo ≤ v.n
  upper : x.hi ≤ v.n
  front : x.live → Prepared v 0 s.front x.lo
  back : x.live → Prepared v 1 s.back x.hi

def pathFields (v : Arena) (x : Interval) (s : Paths) : List Value :=
  [s.front.value,s.back.value,.word (ticket v x false).toUInt64,.word (ticket v x true).toUInt64]

def image (v : Arena) (x : Interval) (s : Paths) := Value.record (pathFields v x s)

theorem inside {v : Arena} {x : Interval} {back : Bool} (upper : x.hi ≤ v.n) (live_ : x.live) :
    x.rank back < v.n := by cases back <;> simp [Interval.rank] <;> unfold Interval.live at live_ <;> omega

theorem ticket_eq (h : x.live) : ticket v x b = handle v.toStore (x.rank b) := by simp [ticket,Interval.pick,h]

theorem ticket_fits {x : Interval} (upper : x.hi ≤ v.n) (back : Bool) : ticket v x back < UInt64.size := by
  by_cases h : x.live
  · rw [ticket_eq h]; exact handle_fit _ (inside upper h)
  · simp [ticket,Interval.pick,h,UInt64.size]

theorem visit_eq {v : Arena} {x : Interval} (upper : x.hi ≤ v.n) (live_ : x.live) (b : Bool) :
    visit v (dir b) (x.cut b) = some (x.rank b) := by
  have lt : x.lo < v.n := Nat.lt_of_lt_of_le live_ upper
  have nz : x.hi ≠ 0 := by unfold Interval.live at live_; omega
  cases b <;> simp [visit,dir,Interval.cut,Interval.rank,lt,nz]

theorem held {v : Arena} {x : Interval} (upper : x.hi ≤ v.n) (live_ : x.live) (b : Bool) :
    handleAt v (dir b) (x.cut b) = ticket v x b := by simp [handleAt,visit_eq upper live_,ticket_eq live_]

theorem past_cut {v : Arena} {x : Interval} (upper : x.hi ≤ v.n) (live_ : x.live) (b : Bool) :
    after v (dir b) (x.cut b) = (x.next b).cut b := by
  rw [after,visit_eq upper live_]
  cases b <;> simp [past,dir,Interval.next,Interval.cut,Interval.rank,live_]

theorem more (x : Interval) (live_ : x.live) (b : Bool) : (x.next b).live ↔ x.lo+1 < x.hi := by
  cases b <;> simp [Interval.next,live_] <;> unfold Interval.live at * <;> omega

theorem untouched {x : Interval} (live_ : x.live) (lt : x.lo+1 < x.hi) (b : Bool) :
    ticket v (x.next b) (!b) = ticket v x (!b) := by
  rw [ticket_eq ((more x live_ b).2 lt),ticket_eq live_]
  cases b <;> simp [Interval.next,live_,Interval.rank]

theorem Ready.side (h : Ready v x s) (lt : x.live) (b : Bool) : Prepared v (dir b) (s.side b) (x.cut b) := by
  cases b
  · exact h.front lt
  · exact h.back lt

theorem Ready.bounds (h : Ready v x s) (b : Bool) : (x.next b).lo ≤ v.n ∧ (x.next b).hi ≤ v.n := by
  have a := h.lower
  have d := h.upper
  by_cases l : x.live <;> cases b <;> simp [Interval.next,l] <;> unfold Interval.live at l <;> omega

theorem Ready.done_ (h : Ready v x s) (no : ¬(x.next b).live) (t : Paths) : Ready v (x.next b) t :=
  ⟨(h.bounds b).1,(h.bounds b).2,fun l => (no l).elim, fun l => (no l).elim⟩

theorem Ready.update (h : Ready v x s) (live_ : x.live) (ok : Prepared v (dir b) t ((x.next b).cut b)) :
    Ready v (x.next b) (s.set b t) := by
  have f := h.front live_
  have k := h.back live_
  refine ⟨(h.bounds b).1,(h.bounds b).2,?_,?_⟩ <;> intro _ <;> cases b <;>
    simp [Interval.next,Interval.cut,dir,live_,Paths.set] at * <;> assumption

end Range

end ViveProofs.Libraries.BTree
