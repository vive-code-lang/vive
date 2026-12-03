-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Observation
import Vive.Compiler.Correspondence.Scheduling.Visit

/-! Label the action selected by a tick. The path through nested joins
    identifies the worker, even if its sibling calls the same procedure.
    A join, propagation of a fault, or a visit to a returned tree selects
    no active instruction. Among active instructions only a jump is silent. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Activation Task)

inductive Side where
  | left
  | right
  deriving DecidableEq

inductive Phase where
  | live
  | fault
  | done (ok : Bool)
  deriving DecidableEq

def phase : Task → Phase
  | .returned (.fault _) .. => .fault
  | .returned (.returned ok _) .. => .done ok
  | _ => .live

theorem Tasks.phase_eq (h : Tasks p scope l r) : phase l = phase r := by cases h <;> rfl

private def Snapshot.phase : Snapshot → Phase
  | .returned none .. => .fault
  | .returned (some (ok,_)) .. => .done ok
  | _ => .live

private theorem phase_snap (t : Task) : (snapshot t).phase = phase t := by
  cases t with
  | returned stop _ _ => cases stop <;> rfl
  | active | joining => rfl

theorem phase_of_snapshot (same : snapshot a = snapshot b) : phase a = phase b := by
  rw [←phase_snap,←phase_snap,same]

inductive Turn where
  | propagate (fromSide : Side)
  | collect (left right : Bool)
  | child (side : Side)
  deriving DecidableEq

def choose (tick : Nat) : Phase → Phase → Turn
  | .fault,_ => .propagate .left
  | _,.fault => .propagate .right
  | .done a,.done b => .collect a b
  | .done _,.live => .child .right
  | .live,.done _ => .child .left
  | .live,.live => .child (if tick % 2 = 0 then .left else .right)

abbrev turn (tick : Nat) (l r : Task) := choose tick (phase l) (phase r)

inductive Action where
  | op (worker : String) (operation : Op)
  | ret (worker : String) (ok : Bool)
  | fault (worker : String)
  | missing (worker : String)
  | idle
  | propagate (fromSide : Side)
  | collect (left right : Bool)
  | inside (side : Side) (action : Action)

def operation (a : Activation) : Option Action :=
  let name := a.frame.proc.decl.name
  match a.frame.proc.code[a.frame.pc]? with
  | some (.jump _) => none
  | some (.step op ..) => some (.op name op)
  | some (.ret ok) => some (.ret name ok)
  | some .fault => some (.fault name)
  | none => some (.missing name)

def action (tick : Nat) : Task → Option Action
  | .active a => operation a
  | .returned .. => some .idle
  | .joining _ _ _ l r =>
    match turn tick l r with
    | .propagate side => some (.propagate side)
    | .collect x y => some (.collect x y)
    | .child .left => (action (tick/2) l).map (.inside .left)
    | .child .right => (action (tick/2) r).map (.inside .right)

theorem Ready.operation_eq (h : Ready p scope a b) (pair : Activations p scope a b) :
    operation a = operation b := by
  cases h with
  | jump l r _ | work l r _ _ _ _ | fault l r | ret l r | fork l r _ _ _ _ _ =>
    simp only [operation,l,r,pair.site.header.2.1]

/-- A parent and its unselected sibling. Selection of a given child
    is stable while that child takes unconditional jumps. -/
structure Branch where
  parent : Activation
  site : Parallel.Site
  cut : Standard.Cut
  side : Side
  sibling : Task

def Branch.place (b : Branch) (child : Task) : Task :=
  match b.side with
  | .left => .joining b.parent b.site b.cut child b.sibling
  | .right => .joining b.parent b.site b.cut b.sibling child

def Branch.selected (b : Branch) (tick : Nat) (child : Task) : Prop :=
  match b.side with
  | .left => turn tick child b.sibling = Turn.child .left
  | .right => turn tick b.sibling child = Turn.child .right

def Branch.nest (b : Branch) (state : Task × σ) := (b.place state.1,state.2)

theorem Branch.kept (same : snapshot l = snapshot r) (chosen : b.selected tick l) :
    Branch.selected b tick r := by
  simpa only [selected,turn,phase_of_snapshot same] using chosen

theorem Branch.same (same : snapshot l = snapshot r) (b : Branch) :
    snapshot (b.place l) = snapshot (b.place r) := by
  unfold place
  cases b.side <;> simp [snapshot,same]

theorem Branch.action {b : Branch} (sel : b.selected tick child) :
    Scheduling.action tick (b.place child) = (Scheduling.action (tick/2) child).map (.inside b.side) := by
  obtain ⟨a,s,c,side,other⟩ := b
  cases side <;> dsimp only [selected] at sel <;> simp [place,Scheduling.action,sel]

private theorem mapped {σ : Type} (x : Result (Task × σ)) (b : Branch) :
    (do let (child,state) ← x; return (b.place child,state)) = x.map b.nest := by
  cases x <;> rfl

private theorem forms {P : Task → Prop} (t : Task)
    (working : ∀ a, P (.active a))
    (joined : ∀ a s c l r, P (.joining a s c l r))
    (done : ∀ ok slots held banks, P (.returned (.returned ok slots) held banks))
    (failed : ∀ msg held banks, P (.returned (.fault msg) held banks)) : P t := by
  cases t with
  | active => apply working
  | joining => apply joined
  | returned stop _ _ => cases stop <;> first | apply done | apply failed

theorem Branch.visit {b : Branch} (chosen : b.selected tick child) :
    Scheduler.visit advance tick s (b.place child) =
      (Scheduler.visit advance (tick/2) s child).map b.nest := by
  rw [←mapped]
  obtain ⟨a,site,c,side,other⟩ := b
  cases side <;> dsimp only [place,selected] at * <;> rw [Scheduler.visit.eq_def]
  all_goals
    induction child using forms <;> induction other using forms <;> simp_all [turn,phase,choose]

end Vive.Compiler.Correspondence.Scheduling
