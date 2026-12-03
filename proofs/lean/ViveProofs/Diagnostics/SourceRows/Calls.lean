-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SourceRows.Actual
import ViveProofs.Diagnostics.SourceRows.Builder

/-! Each generated loan, resolved invocation, result cleanup and resumption jump belongs to the call. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

open Elaboration ControlFlow

private theorem argument (parent : Source d line) (ready : Ready d b)
    (lit : b.literal d line token = .ok (builder,t))
    (resolved : PlaceOperands.actual rs d line builder.toBuilder t formal copy = .ok (places,n)) :
    Ready d {builder with toBuilder := places} := by
  have prior := literal ready lit
  exact prior.places (actual parent prior.1 resolved)

local macro "complete " parent:term : tactic => `(tactic|
  simp only [Yields,Ready,Builder.addLine,All.empty,All.push,All.append] <;>
    repeat' first
      | assumption
      | exact True.intro
      | apply And.intro
      | apply CallsOnly.insert
      | exact Source.new $parent ⟨rfl,by simp [Line.words,Vive.Source.Instruction.words]⟩)

/-- All three target spellings enter the same argument elaborator.
    Establish its source invariant once for the selected pair. -/
private theorem target {f : String × List Ty → Result Builder} {site : Line} {spec : String}
    (ok : (match site.resolvedCall with
      | some [] => pure (spec,[]) >>= f
      | some ts => pure (spec.takeWhile (· != '<'),ts) >>= f
      | none => do
        let (name,spellings) ← nameArg spec
        pure (name, ← spellings.mapM (parseTy params)) >>= f) = .ok value) : ∃ a, f a = .ok value := by
  split at ok
  case' h_3 =>
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  all_goals
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    exact ⟨_,ok⟩

theorem call (parent : Source d site) (ready : Ready d b)
    (hit : prepareCall p scope methods d visible b site pc inv names = .ok out) : Ready d out := by
  unfold prepareCall at hit
  obtain ⟨spec,src,edge⟩ := inv
  obtain ⟨⟨key,spelled⟩,rest⟩ := target hit
  obtain ⟨callee,_,rest⟩ := Result.bind_ok rest
  obtain ⟨tokens,_,rest⟩ := Result.bind_ok rest
  obtain ⟨⟨firstB,bounds⟩,first,rest⟩ := Result.bind_ok rest
  have initial := loop (fun v => Ready d v.1) first ready (by
    rintro ⟨token,formal⟩ _ ⟨builder,targets⟩ prior
    unfold Result.Ensures
    intro out ok
    dsimp only at ok
    split at ok
    · cases Except.ok.inj ok; exact prior
    · obtain ⟨⟨b,t⟩,used,ok⟩ := Result.bind_ok ok
      obtain ⟨⟨places,n⟩,place,ok⟩ := Result.bind_ok ok
      cases Except.ok.inj ok
      exact argument parent prior used place)
  obtain ⟨ops,_,rest⟩ := Result.bind_ok rest
  obtain ⟨types,_,rest⟩ := Result.bind_ok rest
  obtain ⟨⟨actuals,secondB,loans,drops,targets⟩,second,rest⟩ := Result.bind_ok rest
  have carried := loop (fun v => Ready d v.2.1 ∧ All (Source d) v.2.2.2.1) second ⟨initial,All.empty⟩ (by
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
  have final := loop (Ready d) third carried.1 (by
    intro token _ builder prior
    unfold Result.Ensures
    intro out ok
    repeat' first
      | cases Except.ok.inj ok; exact prior
      | obtain ⟨_,_,ok⟩ := Result.bind_ok ok
      | split at ok
      | contradiction)
  obtain ⟨op,selected,done⟩ := Result.bind_ok rest
  have invoked := resolvedCall selected
  obtain ⟨pre,rows,lit,table⟩ := final
  have saved : All (Source d) drops := carried.2
  dsimp only at done
  repeat' first
    | cases Except.ok.inj done; complete parent
    | obtain ⟨_,_,done⟩ := Result.bind_ok done
    | split at done
    | contradiction

end ViveProofs.Diagnostics.SourceRows
