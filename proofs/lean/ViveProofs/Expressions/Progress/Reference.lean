-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Physical
import Vive.Core.Reference.Provider.Determinism
import ViveProofs.Divergence
import ViveProofs.Divergence.Stuck

/-! A prepared worker never reaches a blocked instruction when the
    provider supplies typed responses. With single-valued replies,
    absence of a completed invocation gives one infinite execution. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
open ViveProofs.Divergence (Diverges Configuration CanBlock)
open FrameOccupancy.Composition (Inputs)

def Complete (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (x : Configuration σ) :=
  ∃ result mem state, Provider.Execution p policy oracle x.frame x.stack x.memory x.host result mem state

private theorem unique (fixed : Provider.Functional oracle)
    (a : Provider.Step p policy oracle f stack mem host x s) (b : Provider.Step p policy oracle f stack mem host y t) :
    x = y ∧ s = t := by
  rcases a.comparison b with same | diff
  · exact same
  · exact (diff.disagrees fixed).elim

private theorem infinite {oracle : Provider.Oracle σ} (fixed : Provider.Functional oracle)
    (done : Provider.Execution p policy oracle f ks m state ret out z) : ¬Diverges p policy oracle ⟨f,ks,m,state⟩ := by
  induction done with
  | stop edge =>
    intro inf
    obtain ⟨next,move,_⟩ := inf.tail
    obtain ⟨bad,_⟩ := unique (oracle := oracle) fixed edge move
    cases bad
  | next edge _ rec =>
    intro inf
    obtain ⟨⟨g,ls,mem,h⟩,move,more⟩ := inf.tail
    obtain ⟨eq,rfl⟩ := unique (oracle := oracle) fixed edge move
    cases eq
    exact rec more

theorem unending_iff {x : Configuration σ} (ready : ¬ CanBlock p policy oracle x.frame x.stack x.memory x.host)
    (fixed : Provider.Functional oracle) : Diverges p policy oracle x ↔ ¬Complete p policy oracle x := by
  constructor
  · rintro h ⟨_,_,_,done⟩
    exact infinite (oracle := oracle) fixed done h
  · intro unfinished
    let live := fun q : Configuration σ =>
      ¬ CanBlock p policy oracle q.frame q.stack q.memory q.host ∧ ¬Complete p policy oracle q
    apply Diverges.coinduct (live := live) ⟨ready,unfinished⟩
    rintro ⟨f,ks,m,h⟩ ⟨able,more⟩
    by_cases exists_ : ∃ next state, Provider.Step p policy oracle f ks m h next state
    · obtain ⟨next,state,move⟩ := exists_
      cases next with
      | stop => exact (more ⟨_,_,_,.stop move⟩).elim
      | next g ls mem =>
        refine ⟨⟨g,ls,mem,state⟩,move,fun stop => able (.next move stop),?_⟩
        rintro ⟨_,_,_,done⟩
        exact more ⟨_,_,_,.next move done⟩
    · exact (able (.stop (fun _ _ edge => exists_ ⟨_,_,edge⟩))).elim

theorem unblocked {p : Checked} {oracle : Provider.Oracle σ}
    (progress : ∀ {f ks m st}, Provider.Prefix p policy oracle q args mem host f ks m st →
      ∃ x z, Provider.Step p policy oracle f ks m st x z) :
    ¬ CanBlock p policy oracle (Machine.frame q args) [] mem host := by
  have check {f ks m h} (blocked : CanBlock p policy oracle f ks m h) :
      ¬Provider.Prefix p policy oracle q args mem host f ks m h := by
    induction blocked with
    | stop cannot =>
      intro path
      obtain ⟨_,_,step⟩ := progress path
      exact cannot _ _ step
    | next step _ rec => exact fun run => rec (run.next step)
  exact fun stuck => check stuck .begin

end ViveProofs.Expressions.Progress
