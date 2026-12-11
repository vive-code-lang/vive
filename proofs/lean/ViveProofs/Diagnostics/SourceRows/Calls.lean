-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Arguments
import Vive.Core.Check.Elaboration.Target
import Vive.Core.Check.Elaboration.CallStages
import ViveProofs.Diagnostics.SourceRows.Actual
import ViveProofs.Diagnostics.SourceRows.Builder

/-! Each generated loan, resolved invocation, result cleanup and resumption jump belongs to the call. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

open Elaboration ControlFlow
variable {holds : Line → Prop} {d : Proc} {line site : Line}

private theorem loanRow (elements : Bool) :
    (if elements then "lend elements" else "lend octets") ∈ introduced := by
  cases elements <;> decide

private theorem rangeRow (typed : Bool) :
    (if typed then "view.open" else "slice.open") ∈ introduced := by
  cases typed <;> decide

local macro "complete " parent:term : tactic => `(tactic|
  simp only [Yields,Ready,Builder.addLine,PlaceOperands.Builder.lend,All.empty,All.push,All.append] <;>
    repeat' first
      | assumption
      | exact True.intro
      | apply And.intro
      | apply CallsOnly.insert
      | exact $parent _ rfl (by first | exact loanRow _ | exact rangeRow _ | simp [introduced,Line.words,Vive.Source.Instruction.words])
      | split <;> try simp only [All.push,if_true])

theorem callRows (parent : Accepts holds site.location) (intro_ : Accepts holds d.location) (ready : Ready d b holds)
    (hit : prepareCall p scope methods d visible b site pc inv names = .ok out) : Ready d out holds := by
  unfold prepareCall at hit
  obtain ⟨spec,src,edge⟩ := inv
  obtain ⟨⟨key,spelled⟩,_,rest⟩ := Result.bind_ok hit
  obtain ⟨callee,_,rest⟩ := Result.bind_ok rest
  obtain ⟨tokens,_,rest⟩ := Result.bind_ok rest
  obtain ⟨⟨firstB,bounds⟩,first,rest⟩ := Result.bind_ok rest
  have initial : Ready d firstB holds := by
    apply bindNames_keeps first (fun s => Ready d s holds) ready
    exact fun prior used place =>
      let tmp := literalRows intro_ prior used
      tmp.places (actualRows parent tmp.1 place)
  obtain ⟨ops,_,rest⟩ := Result.bind_ok rest
  obtain ⟨types,_,rest⟩ := Result.bind_ok rest
  obtain ⟨filled,second,rest⟩ := Result.bind_ok rest
  simp only [materializeArgs,bind_pure] at second
  have carried := loop (fun v => Ready d v.builder holds ∧ All holds v.drops) second ⟨initial,All.empty⟩ (by
    rintro ⟨⟨operand,formal⟩,pos⟩ _ args ⟨⟨pre,rows,lit,table⟩,saved⟩
    unfold Result.Ensures
    intro out ok
    dsimp only [CallArgs.push] at ok
    repeat' first
      | cases Except.ok.inj ok; complete parent
      | obtain ⟨_,_,ok⟩ := Result.bind_ok ok
      | split at ok
      | contradiction)
  obtain ⟨finalB,third,rest⟩ := Result.bind_ok rest
  have final := rebindResults_keeps third (fun b => Ready d b holds) carried.1 (fun _ _ _ h => h)
  obtain ⟨op,selected,done⟩ := Result.bind_ok rest
  rw [resolveCall_direct] at selected
  have invoked := resolvedCall selected
  obtain ⟨pre,rows,lit,table⟩ := final
  have saved : All holds filled.drops := carried.2
  have extra : All holds (filled.cleanup d pc edge site.location) := by
    unfold CallArgs.cleanup
    repeat' first | exact saved | simp only [All.empty] | complete parent | split
  cases Except.ok.inj done
  complete parent

theorem call (parent : Source d site) (ready : Ready d b)
    (hit : prepareCall p scope methods d visible b site pc inv names = .ok out) : Ready d out :=
  callRows parent.accepts (header d) ready hit

end ViveProofs.Diagnostics.SourceRows
