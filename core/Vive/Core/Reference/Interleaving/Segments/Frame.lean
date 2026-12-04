-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Running
import Vive.Core.Reference.Library.Adapter.Reader
import Vive.Core.Reference.Interleaving.Host

/-! A typed scheduler frame with symbolic live slots and a precise call stack. Locals, references and aggregate fields are interpreted with the same environment as the library reader. Matching allows arbitrary private banks while retaining every caller’s saved partition and capture list. -/
namespace Vive.Core.Reference.Interleaving.Segments

open Scheduler (Activation Task)
open Library.Adapter (Env Template)
variable {p : Checked} {W V : Type}

abbrev ProcRef (p : Checked) := {name : String // (p.findProc? name).isSome}

def ProcRef.body (r : ProcRef p) := (p.findProc? r.val).get r.property

theorem ProcRef.found (r : ProcRef p) : p.findProc? r.val = some r.body :=
  (Option.some_get _).symm

theorem ProcRef.resolve (r : ProcRef p) : Machine.findProc p r.val = .ok r.body := by
  unfold Machine.findProc; rw [r.found]

structure Point (p : Checked) (W V : Type) where
  ref_ : ProcRef p
  pc : Nat
  slots : Template W V
  deriving DecidableEq

def Point.first (ref_ : ProcRef p) (args : Template W V) : Point p W V :=
  ⟨ref_,0,args.enter ref_.body.decl.locals.length⟩

def Point.frame (s : Point p W V) (e : Env W V) : Machine.Frame := ⟨s.ref_.body,s.pc,e.slots s.slots⟩

theorem Point.entry {r : ProcRef p} (vacant : VacantLocals r.body r.body.decl.locals.length) (e : Env W V) :
    (first r args).frame e = Machine.frame r.body (e.slots args) := by
  simp [frame,first,e.enter _ vacant,Machine.frame]

structure Saved (p : Checked) (W V : Type) where
  origin : Point p W V
  args : List Nat
  yes : Nat
  no : Nat
  deriving DecidableEq

def Saved.frame (s : Saved p W V) (e : Env W V) : Machine.Continuation :=
  ⟨{s.origin.frame e with slots := moveArgs (e.slots s.origin.slots) s.args},s.args,[],s.yes,s.no⟩

def Saved.return_ (s : Saved p W V) (ok : Bool) (out : Template W V) : Point p W V :=
  {s.origin with pc := if ok then s.yes else s.no, slots := s.origin.slots.restore s.args out}

theorem Saved.restored (s : Saved p W V) (e : Env W V) :
    (s.return_ ok out).frame e = ⟨s.origin.ref_.body,if ok then s.yes else s.no,
      restoreArgs (s.frame e).caller.slots s.args (e.slots out)⟩ := by
  simp only [return_,Point.frame,frame]
  rw [e.restore_slots _ _ _ (fun _ _ => rfl)]

structure Cursor (p : Checked) (W V : Type) where
  current : Point p W V
  stack : List (Saved p W V)
  deriving DecidableEq

def Cursor.first (r : ProcRef p) (args : Template W V) : Cursor p W V := ⟨.first r args,[]⟩

inductive Staged : List (Saved p W V) → List Scheduler.Saved → Prop where
  | nil : Staged [] []
  | more {s : Saved p W V} (tail : Staged ss ks) : Staged (s :: ss) (⟨plainCut,noGrants,bs,s.args,tail_⟩ :: ks)

def Cursor.actual (c : Cursor p W V) (e : Env W V) (banks : Array System.Row) (saved : List Scheduler.Saved) : Activation :=
  ⟨c.current.frame e,c.stack.map (·.frame e),noGrants,banks,saved⟩

def Cursor.at (c : Cursor p W V) (e : Env W V) (a : Activation) :=
  ∃ banks saved, Staged c.stack saved ∧ a = c.actual e banks saved

theorem Cursor.begins {r : ProcRef p} (vacant : VacantLocals r.body r.body.decl.locals.length) (e : Env W V) :
    (first r args).at e ⟨Machine.frame r.body (e.slots args),[],noGrants,banks,[]⟩ := by
  exact ⟨banks,[],.nil,by simp [actual,first,Point.entry vacant e]⟩

inductive Head (p : Checked) (W V : Type)
  | active (cursor : Cursor p W V)
  | returned (ok : Bool) (slots : Template W V)
  deriving DecidableEq

def Head.at (head : Head p W V) (e : Env W V) (t : Scheduler.Task) : Prop :=
  match head with
  | .active c => ∃ a, t = Scheduler.Task.active a ∧ c.at e a
  | .returned ok slots => ∃ banks, t = Scheduler.Task.returned (.returned ok (e.slots slots)) noGrants banks

def Head.stopped : Head p W V → Bool
  | .active _ => false
  | .returned .. => true

end Vive.Core.Reference.Interleaving.Segments
