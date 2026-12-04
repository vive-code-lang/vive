-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Events

/-!
# Per-frame pthread lifecycle

A site opens while vacant. Its arms each start from queued and
retain any completed status until retirement. Serial execution
starts the right arm only after the left returns. Process exit
ends every live frame immediately.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

def Stage.begun : Stage → Bool
  | .queued => false
  | _ => true

def Stage.result : Stage → Option Result
  | .complete x => some x
  | _ => none

def Stage.keeps (a b : Stage) :=
  a.begun = b.begun ∧ (a.result.isSome → a = b)
instance : Decidable (Stage.keeps a b) := by unfold Stage.keeps; infer_instance

def Entry.arm (h : Entry) (side : Bool) := if side then h.child else h.caller

def Entry.begin_ (h : Entry) (side : Bool) :=
  if side then {h with child := .running} else {h with caller := .running}

def alike (a b : Entry) := a.lease = b.lease ∧ a.caller.keeps b.caller ∧ a.child.keeps b.child
instance : Decidable (alike a b) := by unfold alike; infer_instance

def Retained : Option Entry → Option Entry → Prop
  | none,none => True
  | some a,some b => alike a b
  | _,_ => False
instance : Decidable (Retained a b) := by cases a <;> cases b <;> unfold Retained <;> infer_instance

def Entered (key : Lease) (side : Bool) (a : Entry) (z : Option Entry) :=
  a.lease = key ∧ a.arm side = .queued ∧ z = some (a.begin_ side) ∧
    (side → key.parallel ∨ a.caller.result.isSome)
instance : Decidable (Entered key side a z) := by unfold Entered; infer_instance

def Event.use (m : Event) (p : Path) := if m.path = p ∨ m.action.fatal then m.action else .internal

def Action.valid (op : Action) (s t : Option Entry) : Prop :=
  match op with
  | .internal => Retained s t
  | .decline .. => s = none ∧ t = none
  | .create key => s = none ∧ t = some ⟨key,.queued,.queued⟩
  | .enter key side => match s with
    | none => False
    | some v => Entered key side v t
  | .retire key a b => s = some ⟨key,.complete a,.complete b⟩ ∧ t = none
  | .halt _ => t = none
  | .invalid => False

instance : Decidable (Action.valid op s t) := by
  cases op <;> unfold Action.valid <;> try infer_instance
  cases s <;> dsimp <;> infer_instance

theorem vacant (other : e.path ≠ p) : (Event.use e p).valid none none := by
  by_cases stop_ : e.action.fatal
  · simp only [Event.use,stop_,or_true,if_true]
    cases eq : e.action <;> simp_all [Action.fatal,Action.valid]
  · simp [Event.use,stop_,other,Action.valid,Retained]

end Vive.C.Service.Body.Scheduling.Threads
