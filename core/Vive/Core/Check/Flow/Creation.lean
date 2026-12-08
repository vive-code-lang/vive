-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.PlainGroups
import Vive.Core.Check.Flow.Lending
import Vive.Core.Check.Flow.Access

/-! Initial states written by a successful primitive. A borrowed
    result may publish a declared root or retain its immediate
    lender. Other values start live in their destination. -/
namespace Vive.Core.Check.Flow.Creation

open Result
open Typing (Env Roots changes applyChanges loanSource writeState)

def borrowed (g : Env) (dst : Nat) (src : Roots) :=
  match g.roots dst with
  | none => SlotState.loan src
  | some named => if (g.ty dst).isWindow then .fromOrigins src.first src.roots.tail else .loan named

theorem issuance (p : Parents c g) (ok : borrowState c s dst src field others = .ok v) :
    v = borrowed g dst (.choices src others field) := by
  simp only [borrowState,←p.slots] at ok
  cases eq : (c.slot dst).origins <;> simp only [eq] at ok
  · rw [borrowed,p.none_ _ eq]
    exact (Except.ok.inj ok).symm
  obtain ⟨ns,declared,ok⟩ := bind_ok ok
  rw [borrowed,p.named _ _ _ eq declared,←p.ty]
  split at ok <;> try contradiction
  split at ok <;> cases Except.ok.inj ok <;> cases others <;> simp [*,SlotState.fromOrigins,LoanOrigin.choices,LoanOrigin.first,LoanOrigin.roots]

def creates (g : Env) (op : Op) (i : Nat) : SlotState :=
  match op with
  | .move .. => (g.roots i).elim .live .loan
  | .destination (.claim _ view _) | .openSpan _ view .. => .borrowed view
  | _ => (loanSource op (g.ty i)).elim .live (borrowed g i)

def noChild (d : Proc) : Op → Prop
  | .openSlice _ src start count => ChildLoans.window? d src start count = none
  | _ => True

def Writes (g : Env) (op : Op) := changes op (creates g op) .vacant = changes op (writeState g op) .vacant

instance : Decidable (Writes g op) := by unfold Writes; infer_instance

def run (g : Env) (s : Live) (op : Op) :=
  if Typing.restoresOctets op then s else applyChanges s (changes op (creates g op) .vacant)

private theorem unchanged {success : Result Live} (h : Ensures (· = v) success) :
    Ensures (· = (v,s)) (do return (←success,s)) := by
  exact Edits.through h (fun _ eq => Edits.out (congrArg (·,s) eq))

private theorem both (s : Live) (i j : Nat) (v : SlotState) :
    (s.setIfInBounds i v).setIfInBounds j v = (s.setIfInBounds j v).setIfInBounds i v := by
  by_cases ne : i = j
  · rw [ne]
  exact Array.setIfInBounds_comm _ _ ne

private theorem hostChanges : changes (.host (.get d a i)) w t = [(d,w d)] := rfl

private theorem moved : changes (.move src dst) (creates g (.move src dst)) .vacant =
    [(dst,(g.roots dst).elim .live .loan),(src,.vacant)] := rfl

set_option maxHeartbeats 0 in
theorem produced (p : Parents c g) (fixed : Edits.repeated op = false) (apart : Typing.Plain.Apart op)
    (child : noChild c.decl op) :
    Ensures (· = (run g s op,s)) (transfer c pc blocked s op) := by
  cases op
  case' bank a | host a | protocol a | destination a | object a => cases a
  case' openWindow w => cases w
  case' borrow _ _ path => obtain ⟨edit,_⟩ := path; cases edit
  all_goals try contradiction
  all_goals dsimp only [transfer]
  all_goals try apply unchanged
  all_goals simp only [ensures_bind,ensures_pure,pure_bind]
  all_goals intros
  all_goals try rfl
  all_goals try exact Array.setIfInBounds_comm _ _ apart
  all_goals try exact both _ _ _ _
  all_goals simp only [run,Typing.restoresOctets,Bool.false_eq_true,↓reduceIte,creates,loanSource,
    HostView.Operation.destination,hostChanges,Typing.changes_table,Typing.changes_fromWords,Typing.changes_scalar,Typing.changes_window]
  case' openSlice.h => simp only [noChild] at child; simp only [child]
  case' host.get.h => rw [p.ty]
  case' move.h src dst _ _ _ _ =>
    rw [moved]
    cases eq : (c.slot dst).origins
    · rw [p.none_ _ eq]
      exact Edits.out (Array.setIfInBounds_comm _ _ apart)
    apply Edits.with_result
    intro ns read
    rw [p.named _ _ _ eq read]
    cases ns <;> exact Edits.with_result (fun _ _ => Edits.out (Array.setIfInBounds_comm _ _ apart))
  all_goals repeat' first
    | rfl
    | apply Edits.out
    | apply Edits.failed
    | apply Edits.with_result; intro _ _
    | rename_i eq; rw [issuance p eq]
    | split
    | contradiction

def direct (op : Op) := !Edits.repeated op || (op matches .endLoans ..)

theorem computes (p : Parents c g) (one : direct op) (apart : Typing.Plain.Apart op) (child : noChild c.decl op) :
    Ensures (· = (run g s op,s)) (transfer c pc blocked s op) := by
  rcases Bool.or_eq_true_iff.mp one with fixed | done_
  · exact produced p (by simpa using fixed) apart child
  split at done_ <;> try contradiction
  dsimp only [transfer]
  simp only [bind_assoc,pure_bind,ensures_bind,ensures_pure,fill_mark]
  intros
  simp [run,Typing.restoresOctets,Typing.group_apply]

theorem direct_local (one : direct op) : Typing.Plain.localOp op := by
  unfold Typing.Plain.localOp
  split <;> first | contradiction | rfl

theorem result (one : direct op) (same : Writes g op) : Typing.result g s op true = run g s op := by
  unfold run
  split
  · exact Typing.Plain.restored (by assumption)
  have taken : Typing.takeState g s op = .vacant :=
    Typing.takeState_vacant (fun _ _ eq => by subst op; contradiction)
  rw [Typing.result_edits (Typing.Plain.ordinary (direct_local one) (by assumption)),taken,←same]

end Vive.Core.Check.Flow.Creation
