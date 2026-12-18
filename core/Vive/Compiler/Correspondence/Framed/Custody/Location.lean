-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Residence

/-! A borrowed value can remain intact while the physical frame
    changes where its owner is stored. Follow a component of that
    owner across any enclosing product transfers. -/
namespace Vive.Compiler.Correspondence.Framed.Custody
open Core Reference
open Frame.Order (Performs)

def select (raw : Reference.Value) (path : PlacePath) : Result Reference.Value :=
  (if path.indirect then
    match raw with
    | .reference target => pure target
    | _ => throw "reference: expected a shared reference"
    else pure raw) >>= fun root => readFields root path.fieldsRev.reverse

theorem read_select {s : Slots} {path : PlacePath} :
    readPlace s slot path = (liveAt s slot >>= (select · path)) := by
  unfold readPlace readRoot select
  rw [bind_assoc]
  rfl

theorem select_empty (v : Reference.Value) : select v {} = .ok v := rfl

/-- The source slot at the time the reference is created may stand
    for one descendant of its lexical owner, and itself contain a
    record with separately allocated descendants. -/
structure Loan where
  place : Residence.Place
  initial : Nat
  path : PlacePath
  consumer : Nat

namespace Loan
variable {l : Loan} {s t : Slots}

def holder (l : Loan) := l.place.slotAt l.initial
def part (l : Loan) := l.place.tailAt l.initial

def command (l : Loan) : Op := .borrow l.consumer l.holder l.path

def Holds (l : Loan) (prior : Slots) (k : Nat) (s : Slots) :=
  ∃ raw referent, liveAt prior l.holder = .ok raw ∧ liveAt s l.consumer = .ok (.reference referent) ∧ select raw l.path = .ok referent ∧
    ∀ x, readFields raw l.part = .ok x → l.place.Visible k s x

abbrev Issues (l : Loan) (width : Nat) (op : Op) :=
  op = .borrow l.consumer l.holder l.path ∧ l.consumer < width ∧ l.consumer ≠ l.holder

theorem Issues.receives (issue : l.Issues s.size op) (act : Performs g dec policy s op e ok t) :
    l.Holds s l.initial t := by
  obtain ⟨rfl,bound,diff⟩ := issue
  obtain ⟨v,get,stored⟩ := Frame.Lifetime.Access.produces (kind:=.loan) rfl bound act
  rw [read_select] at get
  obtain ⟨raw,read,selected⟩ := Result.bind_ok get
  have unchanged := Frame.Lifetime.unchanged (key:=.reg l.holder) act
    (by simp [Frame.Lifetime.stable,Frame.Homes.stable,ScalarInputs.primitiveKeeps,ScalarInputs.written,Ne.symm diff])
  exact ⟨raw,v,read,stored,selected,fun _ h => ⟨raw,unchanged.trans read,h⟩⟩

inductive Action (l : Loan) (width : Nat) (op : Op) : Option Nat → Option Nat → Prop
  | issue (init : l.Issues width op) : Action l width op prev (some l.initial)
  | retain (same : Frame.Homes.stable op l.consumer = true) (part : l.place.Motion width op i j) :
      Action l width op (some i) (some j)
  | end_ : Action l width op prev none

def action (l : Loan) (width : Nat) (op : Op) (prev : Option Nat) : {k // l.Action width op prev k} :=
  if issue : l.Issues width op then ⟨_,.issue issue⟩ else
    match prev with
    | none => ⟨_,.end_⟩
    | some depth =>
      if same : Frame.Homes.stable op l.consumer then
        match l.place.motion width depth op with
        | some step => ⟨_,.retain same step.property⟩
        | none => ⟨_,.end_⟩
      else ⟨_,.end_⟩

theorem Holds.next (state : l.Holds old i s) (act : Performs g d policy s op e ok t)
    (same : Frame.Homes.stable op l.consumer = true) (motion : l.place.Motion s.size op i j) :
    l.Holds old j t := by
  obtain ⟨raw,ref,origin,held,select_,value⟩ := state
  have kept := Frame.Lifetime.unchanged (key:=.reg l.consumer) act same
  exact ⟨raw,ref,origin,kept.trans held,select_,fun x h => motion.move rfl act (value x h)⟩

end Loan
end Vive.Compiler.Correspondence.Framed.Custody
