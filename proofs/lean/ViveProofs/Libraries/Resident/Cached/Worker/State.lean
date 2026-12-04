-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Worker.Code

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

namespace Worker

def result (w : Window) (h : Hooks) (mode : Bool) (pol : RunPolicy) (m : Memory) : Post := fun ok fields after =>
  ∃ ys, fields = w.childArgs ys ∧ Outcome w h mode pol m ok ys after

def slots (mode : Bool) := 4+locals mode
abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (mode : Bool) := At p pol q (slots mode)
abbrev Work (p : Checked) (pol : RunPolicy) (q : CheckedProc) (mode : Bool) (w : Window) (h : Hooks)
    (m t : Memory) (pc : Nat) (s : Bank) := PC p pol q mode pc t s (result w h mode pol m)

def position (w : Window) (mode : Bool) (plan : Option Plan) (s : Bank) :=
  (w.child w.initial s).set (slot mode) (plan.map Plan.value)

def storage (w : Window) (mode : Bool) (keys : Storage) (plan : Option Plan) (s : Bank) :=
  (position w mode plan s).set 7 (Project.slot w keys)

def collected (w : Window) (mode : Bool) (keys : Storage) (flag : Bool) (s : Bank) :=
  (storage w mode keys none s).set 5 (Project.flag flag)

def start (w : Window) (mode : Bool) (s : Bank) :=
  (((position w mode none s).set (snapshot mode) (reg w.n)).set 5 none).set 6 none

def borrowed (w : Window) (mode : Bool) (s : Bank) := (start w mode s).set 4 (w.slice w.initial)

theorem Cleanup.plain (c : Cleanup p false) : c = .discard := by cases c; rfl

theorem Cleanup.supplied (c : Cleanup p true) : ∃ t impl, c = .settle t impl := by
  cases c; exact ⟨_,_,rfl⟩

theorem clear (site : q.code[pc]? = some (.step (.drop idx) y z))
    (read : liveAt (packed n s) idx = .ok v)
    (next : At p pol q n y (Reference.release v m) (Bank.set s idx none) P) : At p pol q n pc m s P := by
  refine At.advance site (ok := true) ?_ next
  simp [runOp,read,bind,pure,Except.bind,Except.pure,Keys.packed_set,-Array.set!_eq_setIfInBounds]

end Worker

end ViveProofs.Libraries.Resident.Cached
