-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Linked
import Vive.Compiler.Optimization.Scheduled.Knowledge
import Vive.Compiler.Optimization.Banks.Clock
import Vive.Core.Reference.Interleaving.Closed

/-! The proof reader can use the validated flow row of active calls
alongside the raw path’s aliases, cell values and interval bounds. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference Interleaving
open FrameOccupancy.Composition (Inputs)
variable {p : Checked} {args : Slots}

structure Names where
  entries : List (String × Nat)
  typed : Bool := false
  replay : Bool := false

def validated (p : Checked) (names : Names) (proc : CheckedProc) : Sites :=
  if names.typed then
    (information p.declarations p proc (kept:=preserved p .byValue)).site p.records proc
  else readings p proc

abbrev Required (p : Checked) (name : String) (names : Names) :=
  names.typed = true → Nonempty (Hosted.Certificate p.declarations p name)

/-- The prefix of the actual source schedule supplies the current
frame when entry argument tags alone are insufficient. -/
def Support (p : Checked) (policy : RunPolicy) (names : Names) (x : Banks.Process) :=
  names.typed = true → ∀ {t w}, x = some (t,w) → ∃ methods root args,
    Hosted.Control p methods ∧ Hosted.Forest p.declarations p methods policy root args t

theorem Support.initial (needed : Required p name names) (hit : p.findProc? name = some root)
    (given : Inputs p.records root.decl args) :
    Support p policy names (some (Scheduler.boot root args grants mem i)) := by
  rintro enable _ _ eq
  obtain ⟨cert⟩ := needed enable
  cases Option.some.inj (hit.symm.trans cert.resolved)
  cases eq
  have seed : Hosted.Began p.declarations p cert.frame.names cert.proc args :=
    ⟨⟨name,cert.frame.root,cert.resolved,⟨cert.frame⟩⟩,cert.ordinary,given⟩
  exact ⟨_,_,_,cert.control,.active seed ⟨_,.root,.entry⟩⟩

theorem Support.tick (h : Support p policy names x) : Support p policy names (Banks.tick p cfg policy i x) := by
  rintro enable t w eq
  obtain ⟨⟨old,prev⟩,seen,ran⟩ := Option.bind_eq_some.mp eq
  have actual : Scheduler.step p cfg policy i prev old = .ok (t,w) := by
    cases op : Scheduler.step p cfg policy i prev old <;> simp only [op,Except.toOption] at ran <;> cases ran; rfl
  obtain ⟨methods,root,args,ok,prior⟩ := h enable seen
  have answers : Hosted.Respondent p methods Hosted.closed := fun _ _ _ _ _ _ _ _ _ _ no => by cases no
  exact ⟨_,_,_,ok,(prior.step ok answers (Hosted.ordinaryVisit (host := ()) actual)).1⟩

/-- A hosted prefix already records the published frame of every leaf.
    Its retained inputs therefore satisfy the optimizer's by-value rule. -/
private theorem published : Provider.Supply.Implies (Hosted.Supply p) (Assumptions.byValue.grant p) := by
  rintro d args ok _ ⟨typed,staged,rfl⟩
  refine ⟨typed,?_⟩
  intro i kept
  cases slot : d.args[i]? with
  | none => simp [Foreign.retainedInput,slot] at kept
  | some x =>
    obtain ⟨bound,at_⟩ := List.getElem?_eq_some_iff.mp slot
    have held := (Bool.and_eq_true_iff.mp kept).2
    simp [slot,Bool.and_assoc] at held
    cases ok <;> simp [Provider.commit,Array.getElem?_ofFn,bound,at_,held]

theorem Support.holds (h : Support p policy names (some (.active a,w)))
    (facts : Holds (readings p a.frame.proc a.frame.pc) a.frame.slots) :
    Holds (validated p names a.frame.proc a.frame.pc) a.frame.slots := by
  unfold validated
  split
  · rename_i enable
    obtain ⟨_,_,_,_,prior⟩ := h enable rfl
    cases prior with
    | active input path =>
      obtain ⟨width,rows,checked,_,args,matches_⟩ := (input.frame path).1
      obtain ⟨start,_,past⟩ := path
      have arity := past.frame_size.symm.trans width
      have steps := visited (mode:=.byValue) (past.transport published)
      have initial : Correspondence.Frame.Homes.Holds [] start := by simp [Correspondence.Frame.Homes.Holds]
      have values := (WordFlow.onVisitState steps arity initial).2
      refine ⟨⟨args,?_⟩,values.words,Loans.onVisit steps arity,values.cells,Intervals.onVisit steps initial,values.fields,facts.guard⟩
      change FrameOccupancy.Composition.Matches p.records args
        (FrameOccupancy.Composition.factsAt p.records a.frame.proc.decl
         ((Check.flowStates p.declarations a.frame.proc.decl a.frame.proc.code p.withoutErr (CallFrame.infer p)).toOption.getD #[]) a.frame.pc) a.frame.slots
      rw [checked]
      exact matches_
  · exact facts

end Vive.Compiler.Optimization.Scheduled
