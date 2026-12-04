-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Progress.Inputs
import Vive.Core.Reference.Provider.Determinism
import ViveProofs.Divergence
import ViveProofs.Divergence.Stuck

/-! Under a functional provider, a serial invocation has exactly
    one behavior. An infinite run rules out a finite result and
    every blocked prefix. Their joint absence yields a run. -/
namespace ViveProofs.Expressions.Progress
open Vive.Core Reference Vive.Compiler.Correspondence
open ViveProofs.Divergence (Diverges Configuration CanBlock)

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

private theorem exclusive {oracle : Provider.Oracle σ} (fixed : Provider.Functional oracle)
    (stuck : CanBlock g policy oracle f ks m x) : ¬Diverges g policy oracle ⟨f,ks,m,x⟩ := by
  induction stuck with
  | stop no =>
    intro h
    obtain ⟨_,s,_⟩ := h.tail
    exact no _ _ s
  | next first _ ih =>
    intro h
    obtain ⟨⟨f,ks,m,u⟩,s,r⟩ := h.tail
    obtain ⟨same,rfl⟩ := unique (oracle := oracle) fixed first s
    cases same
    exact ih r

theorem classified {s : Configuration σ} (fixed : Provider.Functional oracle) : Diverges g policy oracle s ↔
    ¬Complete g policy oracle s ∧ ¬CanBlock g policy oracle s.frame s.stack s.memory s.host := by
  constructor
  · intro inf
    have ok : ¬CanBlock g policy oracle s.frame s.stack s.memory s.host := fun h => exclusive (oracle := oracle) fixed h inf
    exact ⟨(unending_iff (oracle := oracle) ok fixed).mp inf,ok⟩
  · rintro ⟨no,yes⟩
    exact (unending_iff (oracle := oracle) yes fixed).mpr no

end ViveProofs.Expressions.Progress
