-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Changes

/-!
# Pthread ownership before and after each native action

An open frame, a started caller and a started child each owe one
retirement at their own path. A completed arm cannot change its
status while its companion executes. A serial arm incurs the same
frame obligation without creating an operating-system handle.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

inductive Point where
  | frame
  | run (side : Bool)
  deriving DecidableEq

def Point.begun (point : Point) (v : Entry) :=
  match point with
  | .frame => true
  | .run side => (v.arm side).begun

def owing (point : Point) : Option Entry → List Lease
  | none => []
  | some v => if point.begun v then [v.lease] else []

def arrival (point : Point) (op : Action) : Option Lease :=
  match point,op with
  | .frame,.create h => some h
  | .run side,.enter h which => if side == which then some h else none
  | _,_ => none

def retired : Action → Option Lease
  | .retire h .. => some h
  | _ => none

theorem kept (h : Retained x y) : owing point x = owing point y := by
  cases x <;> cases y <;> try contradiction
  · rfl
  · obtain ⟨keys,left,right⟩ := h
    cases point with
    | frame => simp [owing,Point.begun,keys]
    | run side => cases side <;> simp [owing,Point.begun,Entry.arm,left.1,right.1,keys]

theorem booked (h : Entered lease side a t) :
    owing point (some a) ++ (arrival point (.enter lease side)).toList = owing point t := by
  obtain ⟨keys,idle,rfl,_⟩ := h
  cases point with
  | frame => cases side <;> simp [owing,Point.begun,Entry.begin_,arrival]
  | run which =>
    cases side <;> cases which <;> simp [Entry.arm] at idle <;>
      simp [owing,Point.begun,Entry.begin_,Entry.arm,arrival,idle,keys,Stage.begun]

theorem Action.balance (valid : Action.valid op x y) (safe : op.fatal = false) (point : Point) :
    owing point x ++ (arrival point op).toList = (retired op).toList ++ owing point y := by
  cases op with
  | halt _ => contradiction
  | invalid => contradiction
  | decline _ _ _ =>
    obtain ⟨rfl,rfl⟩ := valid
    cases point <;> rfl
  | internal =>
    have eq := kept (point := point) valid
    cases point <;> simp [eq,arrival,retired]
  | create h =>
    obtain ⟨rfl,rfl⟩ := valid
    cases point with
    | frame => rfl
    | run side => cases side <;> rfl
  | retire h a b =>
    obtain ⟨rfl,rfl⟩ := valid
    cases point with
    | frame => rfl
    | run side => cases side <;> rfl
  | enter h side =>
    cases x
    · contradiction
    · exact booked valid

theorem Event.safe (ok : e.action.fatal = false) : (Event.use e p).fatal = false := by
  unfold use
  split <;> first | exact ok | rfl

end Vive.C.Service.Body.Scheduling.Threads
