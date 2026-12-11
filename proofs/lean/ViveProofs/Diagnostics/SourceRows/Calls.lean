-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Arguments
import Vive.Core.Check.Elaboration.Target
import ViveProofs.Diagnostics.SourceRows.Actual
import ViveProofs.Diagnostics.SourceRows.Builder

/-! Each generated loan, resolved invocation, result cleanup and resumption jump belongs to the call. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

open Elaboration ControlFlow
variable {holds : Line → Prop} {d : Proc} {line site : Line}

private theorem argument (parent : Accepts holds line.location) (intro_ : Accepts holds d.location) (ready : Ready d b holds)
    (lit : b.literal d line token = .ok (builder,t))
    (resolved : PlaceOperands.actual rs d line builder.toBuilder root formal copy = .ok (places,n)) :
    Ready d {builder with toBuilder := places} holds := by
  have prior := literalRows intro_ ready lit
  exact prior.places (actualRows parent prior.1 resolved)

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
  obtain ⟨⟨key,spelled⟩,rest⟩ := target_selected hit
  obtain ⟨callee,_,rest⟩ := Result.bind_ok rest
  obtain ⟨tokens,_,rest⟩ := Result.bind_ok rest
  obtain ⟨⟨firstB,bounds⟩,first,rest⟩ := Result.bind_ok rest
  have initial := loop (fun v => Ready d v.1 holds) first ready (by
    rintro ⟨token,formal⟩ _ ⟨builder,targets⟩ prior
    unfold Result.Ensures
    intro out ok
    dsimp only at ok
    split at ok
    · cases Except.ok.inj ok; exact prior
    · obtain ⟨⟨b,t⟩,used,ok⟩ := Result.bind_ok ok
      obtain ⟨⟨places,n⟩,place,ok⟩ := Result.bind_ok ok
      cases Except.ok.inj ok
      exact argument parent intro_ prior used place)
  obtain ⟨ops,_,rest⟩ := Result.bind_ok rest
  obtain ⟨types,_,rest⟩ := Result.bind_ok rest
  obtain ⟨⟨actuals,secondB,loans,drops,targets⟩,second,rest⟩ := Result.bind_ok rest
  have carried := loop (fun v => Ready d v.2.1 holds ∧ All holds v.2.2.2.1) second ⟨initial,All.empty⟩ (by
    rintro ⟨⟨operand,formal⟩,pos⟩ _ ⟨as_,work,stored,ds,ns⟩ ⟨⟨pre,rows,lit,table⟩,saved⟩
    unfold Result.Ensures
    intro out ok
    dsimp only at ok
    repeat' first
      | cases Except.ok.inj ok; complete parent
      | obtain ⟨_,_,ok⟩ := Result.bind_ok ok
      | split at ok
      | contradiction)
  obtain ⟨finalB,third,rest⟩ := Result.bind_ok rest
  have final := loop (fun b => Ready d b holds) third carried.1 (by
    intro token _ builder prior
    unfold Result.Ensures
    intro out ok
    repeat' first
      | cases Except.ok.inj ok; exact prior
      | obtain ⟨_,_,ok⟩ := Result.bind_ok ok
      | split at ok
      | contradiction)
  obtain ⟨op,selected,done⟩ := Result.bind_ok rest
  rw [resolveCall_direct] at selected
  have invoked := resolvedCall selected
  obtain ⟨pre,rows,lit,table⟩ := final
  have saved : All holds drops := carried.2
  dsimp only at done
  repeat' first
    | cases Except.ok.inj done; complete parent
    | obtain ⟨_,_,done⟩ := Result.bind_ok done
    | split at done
    | contradiction

theorem call (parent : Source d site) (ready : Ready d b)
    (hit : prepareCall p scope methods d visible b site pc inv names = .ok out) : Ready d out :=
  callRows parent.accepts (header d) ready hit

end ViveProofs.Diagnostics.SourceRows
