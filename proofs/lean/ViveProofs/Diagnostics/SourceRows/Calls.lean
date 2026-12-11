-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration.CallStages
import ViveProofs.Diagnostics.SourceRows.Actual
import ViveProofs.Diagnostics.SourceRows.Builder

/-! Each generated loan, resolved invocation, result cleanup and resumption jump belongs to the call. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

open Elaboration
variable {holds : Line → Prop} {d : Proc} {line site : Line}

private theorem loanRow (elements : Bool) :
    (if elements then "lend elements" else "lend octets") ∈ introduced := by
  cases elements <;> decide

private theorem rangeRow (typed : Bool) :
    (if typed then "view.open" else "slice.open") ∈ introduced := by
  cases typed <;> decide

private theorem lent {b : PlaceOperands.Builder} (parent : Accepts holds site.location)
    (pre : All holds b.before) : All holds (b.lend site n ty elements).before :=
  All.push.mpr ⟨pre,parent _ rfl (loanRow elements)⟩

private theorem cleanup {args : CallArgs} (parent : Accepts holds loc) (saved : All holds args.drops) :
    All holds (args.cleanup d pc edge loc) := by
  unfold CallArgs.cleanup
  split
  · exact All.empty
  dsimp only
  split
  · exact All.empty
  split
  · split
    · exact All.push.mpr ⟨saved,parent _ rfl (by simp [introduced,Line.words,Vive.Source.Instruction.words])⟩
    · exact saved
  · exact saved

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
  have carried := materialize_keeps second (fun v => Ready d v.builder holds ∧ All holds v.drops)
    ⟨initial,All.empty⟩ (by
      intro args pos op mode prior
      cases op
      case' place => cases mode
      all_goals dsimp only [CallArgs.issue,CallArgs.unused,CallArgs.push]
      case direct | shadow => exact prior
      case discard =>
        refine ⟨prior.1,All.push.mpr ⟨prior.2,parent _ rfl ?_⟩⟩
        simp [introduced,Line.words,Vive.Source.Instruction.words]
      case loan =>
        split
        · exact ⟨⟨lent parent prior.1.1,prior.1.2⟩,prior.2⟩
        split <;> exact prior
      case range =>
        refine ⟨⟨All.push.mpr ⟨?_,parent _ rfl (rangeRow _)⟩,prior.1.2⟩,prior.2⟩
        split
        · exact lent parent prior.1.1
        · exact prior.1.1)
  obtain ⟨finalB,third,rest⟩ := Result.bind_ok rest
  have final := rebindResults_keeps third (fun b => Ready d b holds) carried.1 (fun _ _ _ h => h)
  obtain ⟨op,selected,done⟩ := Result.bind_ok rest
  rw [Frames.read_eq] at selected
  have invoked := resolvedCall selected
  obtain ⟨pre,rows,lit,table⟩ := final
  have extra := cleanup (d := d) (pc := pc) (edge := edge) parent carried.2
  cases Except.ok.inj done
  simp only [Ready,Builder.addLine,All.empty,All.push,All.append,true_and]
  refine ⟨⟨⟨⟨rows,pre⟩,parent _ rfl ?_⟩,extra⟩,lit,CallsOnly.insert table invoked⟩
  simp [introduced,Line.words,Vive.Source.Instruction.words]

theorem call (parent : Source d site) (ready : Ready d b)
    (hit : prepareCall p scope methods d visible b site pc inv names = .ok out) : Ready d out :=
  callRows parent.accepts (header d) ready hit

end ViveProofs.Diagnostics.SourceRows
