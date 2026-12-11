-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.MatchCalls
import ViveProofs.Diagnostics.SourceRows.Origin

/-! A matching call introduces a call and a sequence of case tests at its own site. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

open ControlFlow

private theorem variant (parent : Source d line) (start : Carries d base)
    (ok : Syntax.Variants.matchValue records base line name words = .ok out) : Carries d out := by
  simp only [Syntax.Variants.matchValue,pure_bind] at ok
  repeat' first
    | split at ok
    | obtain ⟨_,read,ok⟩ := Result.bind_ok ok
    | contradiction
  all_goals
    cases Except.ok.inj ok
    exact loop (Carries d) read start (by
      rintro ⟨⟨tag,payload,hit⟩,i⟩ _ s ⟨same,prior⟩
      rw [Result.ensures_pure]
      refine ⟨same,All.push.mpr ⟨prior,parent.new ?_⟩⟩
      exact ⟨rfl,by simp [Line.words,Vive.Source.Instruction.words]⟩)

private theorem appended (parent : Source d site)
    (ok : Syntax.Variants.matchValue records input site held arms = .ok result)
    (header : input.location = d.location) (origin : All (Source d) body) (added : input.body = body.push line)
    (loc : line.location = site.location) (call : line.words.head? = some "call") : Carries d result := by
  refine variant parent ⟨header,?_⟩ ok
  rw [added]
  exact All.push.mpr ⟨origin,parent.new ⟨loc,by intro eq; simp [eq] at call⟩⟩

private abbrev State := MProd Proc (MProd (Std.HashSet String) (Array Nat))

theorem matched (ok : matchCalls records scope d = .ok (out,names)) : Carries d out := by
  unfold matchCalls at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨state,read,done⟩ := Result.bind_ok ok
    rw [←Array.forIn_toList] at read
    have final := loop (fun x : State => Carries d x.1) read ⟨rfl,All.empty⟩ (by
      rintro site member ⟨b,results,starts⟩ ⟨header,origin⟩
      have parent := Source.original (d := d) (line := site) (by simpa using member)
      dsimp only
      split
      · rw [Result.ensures_bind]
        intro emitted ran
        have grew : Carries d emitted := by
          have run := explained ran
          repeat' first
            | exact appended parent run header origin rfl rfl rfl
            | obtain ⟨_,_,run⟩ := Result.bind_ok run
            | split at run
            | contradiction
        simp only [pure_bind,Result.ensures_pure]
        exact grew
      · rw [Result.ensures_pure]
        exact ⟨header,All.push.mpr ⟨origin,parent⟩⟩)
    obtain ⟨body,results,starts⟩ := state
    cases (Prod.mk.inj (Except.ok.inj done)).1
    exact ⟨final.location,final.rows⟩
  · cases (Prod.mk.inj (Except.ok.inj ok)).1
    exact Carries.refl _

end ViveProofs.Diagnostics.SourceRows
