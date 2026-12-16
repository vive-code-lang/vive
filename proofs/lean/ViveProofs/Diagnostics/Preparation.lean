-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Instructions
import ViveProofs.Text.Prefix

/-! VC-018. Characterize every rejection during operand elaboration
    by the source PC that failed, an unresolved priority, or a declaration conflict
    after all instructions were processed. -/
namespace ViveProofs.Diagnostics.Preparation
open Vive.Core Check.Elaboration

def display (site cause : String) :=
  if cause.startsWith (site ++ ":") then cause else s!"{site}: {cause}"

theorem prefixed (site cause : String) : s!"{site}: {cause}".startsWith (site ++ ":") := by
  apply (Text.startsWith_iff ..).mpr
  refine ⟨' ' :: cause.data,?_⟩
  change ((([] ++ site.data) ++ [':',' ']) ++ cause.data) ++ [] = (site.data ++ [':']) ++ ' ' :: cause.data
  simp

theorem retains_site (site cause : String) : (display site cause).startsWith (site ++ ":") := by
  unfold display
  split
  · assumption
  · exact prefixed ..

abbrev Names := Std.HashSet String
abbrev State := Builder × Array Nat

def initial (d : Proc) : State := (Builder.initial (ValueInputs.bodyScope d),#[])

def step (p : Program) (scope : ProcedureScope) (methods : MethodLookup) (d : Proc) (matches_ : Names)
    (s : State) (pc : Nat) (line : Line) : Result State := do
  let b ← problemAt line.location (prepareLine p scope methods d (ValueInputs.bodyScope d) matches_ s.1 pc line)
  return b.schedule d (s.2.push s.1.lines.size) s.1.initializers.size

theorem step_error {s : State} :
    step p scope methods d matches_ s pc line = .error msg ↔
      ∃ why, prepareLine p scope methods d (ValueInputs.bodyScope d) matches_ s.1 pc line = .error why ∧
        msg = display line.location why := by
  unfold step problemAt
  cases prepareLine p scope methods d (ValueInputs.bodyScope d) matches_ s.1 pc line <;>
    simp [bind,Except.bind,pure,Except.pure,Except.mapError,display]
  exact eq_comm

theorem read_eq (p : Program) (scope : ProcedureScope) (methods : MethodLookup) (d : Proc) (matches_ : Names) :
    prepareLines p scope methods d matches_ = foldLines d.body (initial d) (step p scope methods d matches_) := by
  simp only [prepareLines,Frames.ofBody_eq]
  rfl

/-- A reported instruction failure identifies the complete sequence of
    successful prior elaborations through its builder state. -/
structure At (p : Program) (scope : ProcedureScope) (methods : MethodLookup) (d : Proc) (matches_ : Names)
    (pc : Nat) (line : Line) (state : State) (cause msg : String) : Prop where
  first : Instructions.Rejection (step p scope methods d matches_) d.body (initial d) pc line state msg
  issue : prepareLine p scope methods d (ValueInputs.bodyScope d) matches_ state.1 pc line = .error cause
  reported : msg = display line.location cause

theorem At.located (h : At p scope methods d matches_ pc line state cause msg) :
    msg.startsWith (line.location ++ ":") := by rw [h.reported]; apply retains_site

theorem lines_error_iff :
    prepareLines p scope methods d matches_ = .error msg ↔
      ∃ pc line state cause, At p scope methods d matches_ pc line state cause msg := by
  rw [read_eq,Instructions.fold_error_iff]
  constructor
  · rintro ⟨pc,line,state,first⟩
    obtain ⟨why,err,txt⟩ := step_error.mp first.failure
    exact ⟨pc,line,state,why,first,err,txt⟩
  · rintro ⟨pc,line,state,_,failed⟩
    exact ⟨pc,line,state,failed.first⟩

def Failure (p : Program) (scope : ProcedureScope) (methods : MethodLookup) (d : Proc) (matches_ : Check.MatchResults)
    (msg : String) :=
  needsPreparation d matches_ ∧
  ((∃ pc line state cause, At p scope methods d matches_.names pc line state cause msg) ∨
    ∃ b starts, prepareLines p scope methods d matches_.names = .ok (b,starts) ∧
      (b.toBuilder.priorityPlaces p.records d = .error msg ∨
       ∃ places cause, b.toBuilder.priorityPlaces p.records d = .ok places ∧
         let ready := {b with toBuilder := places}
         ready.validate p d (ready.finish d (matches_.originals d) starts) = .error cause ∧ msg = s!"{d.location}: {cause}"))

theorem error_iff : prepare p scope methods d matches_ = .error msg ↔ Failure p scope methods d matches_ msg := by
  simp only [Failure,←lines_error_iff,prepare,prepareWithLabels,Option.elim_none]
  by_cases needed : needsPreparation d matches_
  · simp only [needed,if_pos, true_and]
    cases prepareLines p scope methods d matches_.names with
    | error e => simp [bind,Except.bind,pure,Except.pure]
    | ok state =>
      obtain ⟨b,starts⟩ := state
      cases found : b.toBuilder.priorityPlaces p.records d with
      | error e => simp [and_assoc,found,bind,Except.bind,pure,Except.pure]
      | ok places =>
        let ready := {b with toBuilder := places}
        cases hit : ready.validate p d (ready.finish d (matches_.originals d) starts) <;>
          simp [and_assoc,found,ready,hit,bind,Except.bind,pure,Except.pure,Except.mapError] <;> exact eq_comm
  · simp [needed,pure,Except.pure]

end ViveProofs.Diagnostics.Preparation
