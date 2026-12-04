-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Divergence.Segment
import Vive.Core.Reference.Provider.Caller

/-!
# Divergence under a saved caller

A serial execution with a continuation diverges exactly when its
callee can diverge independently, or the callee can return and
the resumed caller can diverge. Each branch follows a consistent
execution with the original oracle, memory and host state.
-/
namespace ViveProofs.Divergence
open Vive.Core Reference

open Machine
open ParallelReturn (resumeCaller)
variable {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ}

def Configuration.under (s : Configuration σ) (saved : Machine.Continuation) (ks : List Machine.Continuation) :=
  {s with stack := s.stack ++ saved :: ks}

def resume (saved : Machine.Continuation) (ks : List Machine.Continuation) (bit : Bool) (out : Slots) (m : Memory)
    (h : σ) : Configuration σ := ⟨resumeCaller saved bit out,ks,m,h⟩

theorem Continues.under (step : Continues p policy oracle a b) (saved : Machine.Continuation) (ks : List Machine.Continuation) :
    Continues p policy oracle (a.under saved ks) (b.under saved ks) := Provider.Step.under step saved ks

theorem Diverges.under (div : Diverges p policy oracle s) (saved : Machine.Continuation) (ks : List Machine.Continuation) :
    Diverges p policy oracle (s.under saved ks) := by
  apply Diverges.coinduct (live := fun a => ∃ b, Diverges p policy oracle b ∧ b.under saved ks = a) ⟨s,div,rfl⟩
  rintro _ ⟨b,more,rfl⟩
  obtain ⟨u,step,tail⟩ := more.tail
  exact ⟨_,step.under saved ks,u,tail,rfl⟩

private theorem returned (run : Provider.Execution p policy oracle f stack m h stop n k)
    (eq : stop = .returned bit out) (saved : Machine.Continuation) (ks : List Machine.Continuation) :
    Segment p policy oracle ⟨f,stack ++ saved :: ks,m,h⟩ (resume saved ks bit out n k) := by
  induction run with
  | stop step =>
    cases eq
    refine .cons ?_ .nil
    exact step.under saved ks
  | next step _ ih =>
    refine .cons ?_ (ih eq)
    exact step.under saved ks

theorem Segment.resumed (run : Provider.Execution p policy oracle f stack m h (.returned bit out) n k)
    (saved : Machine.Continuation) (ks : List Machine.Continuation) :
    Segment p policy oracle ⟨f,stack ++ saved :: ks,m,h⟩ (resume saved ks bit out n k) :=
  returned run rfl saved ks

def ReturnsTo (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (s : Configuration σ)
    (saved : Machine.Continuation) (ks : List Machine.Continuation) :=
  ∃ bit out n k, Provider.Execution p policy oracle s.frame s.stack s.memory s.host (.returned bit out) n k ∧
    Diverges p policy oracle (resume saved ks bit out n k)

theorem Continues.separated {s : Configuration σ} (step : Continues p policy oracle (s.under saved ks) t) :
    (∃ b, Continues p policy oracle s b ∧ b.under saved ks = t) ∨
      ∃ bit out n k, Provider.Step p policy oracle s.frame s.stack s.memory s.host (.stop (.returned bit out) n) k ∧
        resume saved ks bit out n k = t := by
  obtain ⟨f,tail,m,h⟩ := t
  obtain ⟨a,inner,eq⟩ := Provider.Step.under_iff.mp step
  cases a with
  | next g stack mem =>
    cases eq
    exact .inl ⟨⟨f,stack,m,h⟩,inner,rfl⟩
  | stop outcome mem =>
    cases outcome with
    | fault why => contradiction
    | returned bit out =>
      cases eq
      exact .inr ⟨bit,out,m,h,inner,rfl⟩

theorem Diverges.under_iff {s : Configuration σ} :
    Diverges p policy oracle (s.under saved ks) ↔ Diverges p policy oracle s ∨ ReturnsTo p policy oracle s saved ks := by
  constructor
  · intro run
    by_cases resumed : ReturnsTo p policy oracle s saved ks
    · exact .inr resumed
    left
    let alive := fun (a : Configuration σ) => Diverges p policy oracle (a.under saved ks) ∧ ¬ ReturnsTo p policy oracle a saved ks
    apply Diverges.coinduct (live := alive) ⟨run,resumed⟩
    rintro a ⟨inf,no⟩
    obtain ⟨b,step,more⟩ := inf.tail
    rcases step.separated with ⟨t,inner,rfl⟩ | ⟨bit,out,n,k,last,rfl⟩
    · refine ⟨t,inner,more,?_⟩
      rintro ⟨_,_,_,_,ret,after_⟩
      exact no ⟨_,_,_,_,.next inner ret,after_⟩
    · exact (no ⟨bit,out,n,k,.stop last,more⟩).elim
  · rintro (inf | ⟨_,_,_,_,run,more⟩)
    · exact inf.under saved ks
    · exact (Segment.resumed run saved ks).infinite more

end ViveProofs.Divergence
