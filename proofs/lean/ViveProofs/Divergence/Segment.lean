-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Divergence.Serial

/-!
# Finite segments of an infinite serial run

A sequence of macro steps gives an instruction stream when each
macro step traverses a nonempty finite segment of successful
provider transitions. The construction preserves the particular
oracle replies chosen along the path.
-/
namespace ViveProofs.Divergence
open Vive.Core Reference

variable {p : Checked} {policy : RunPolicy} {oracle : Provider.Oracle σ}

inductive Segment (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) :
    Configuration σ → Configuration σ → Prop where
  | nil : Segment p policy oracle s s
  | cons (first : Continues p policy oracle s t) (later : Segment p policy oracle t u) : Segment p policy oracle s u

def Advances (p : Checked) (policy : RunPolicy) (oracle : Provider.Oracle σ) (s t : Configuration σ) :=
  ∃ middle, Continues p policy oracle s middle ∧ Segment p policy oracle middle t

theorem Advances.one (first : Continues p policy oracle s t) : Advances p policy oracle s t := ⟨t,first,.nil⟩

theorem Advances.segment (run : Advances p policy oracle s t) : Segment p policy oracle s t := by
  obtain ⟨_,one,tail⟩ := run
  exact .cons one tail

theorem Segment.before (first : Segment p policy oracle s t) (more : Advances p policy oracle t u) :
    Advances p policy oracle s u := by
  induction first with
  | nil => exact more
  | cons step _ ih => exact ⟨_,step,(ih more).segment⟩

theorem Diverges.blocks {live : Configuration σ → Prop} (start : live s)
    (step : ∀ a, live a → ∃ b, Advances p policy oracle a b ∧ live b) : Diverges p policy oracle s := by
  let possible := fun a => ∃ b, Segment p policy oracle a b ∧ live b
  apply Diverges.coinduct (live := possible) ⟨_,.nil,start⟩
  intro a ⟨b,path,ok⟩
  cases path with
  | cons move tail => exact ⟨_,move,_,tail,ok⟩
  | nil =>
    obtain ⟨_,⟨_,one,tail⟩,continue_⟩ := step _ ok
    exact ⟨_,one,_,tail,continue_⟩

theorem Segment.infinite (path : Segment p policy oracle s t) (more : Diverges p policy oracle t) :
    Diverges p policy oracle s := by
  apply Diverges.coinduct (live := fun a => ∃ b, Segment p policy oracle a b ∧ Diverges p policy oracle b) ⟨_,path,more⟩
  intro a ⟨b,next,div⟩
  cases next with
  | cons one tail => exact ⟨_,one,_,tail,div⟩
  | nil =>
    obtain ⟨t,m,tail⟩ := div.tail
    exact ⟨t,m,t,.nil,tail⟩

private theorem ordinaryNext (div : Diverges p policy oracle ⟨f,ks,m,h⟩)
    (step : Machine.advance p policy f ks m = .ok next) :
    ∃ g ls n, next = .next g ls n ∧ Diverges p policy oracle ⟨g,ls,n,h⟩ := by
  obtain ⟨⟨g,ls,n,k⟩,move,tail⟩ := div.tail
  change Provider.Step p policy oracle f ks m h (.next g ls n) k at move
  cases move with
  | ordinary read => exact ⟨g,ls,n,Except.ok.inj (step.symm.trans read),tail⟩
  | foreign call => exact (call.no_ordinary _ _ step).elim

theorem Diverges.ordinary (div : Diverges p policy oracle ⟨f,ks,m,h⟩)
    (step : Machine.advance p policy f ks m = .ok (.next g ls n)) :
    Diverges p policy oracle ⟨g,ls,n,h⟩ := by
  obtain ⟨_,_,_,same,tail⟩ := ordinaryNext div step
  cases same
  exact tail

theorem Diverges.noStop (div : Diverges p policy oracle ⟨f,ks,m,h⟩)
    (step : Machine.advance p policy f ks m = .ok (.stop outcome n)) : False := by
  obtain ⟨_,_,_,bad,_⟩ := ordinaryNext div step
  contradiction

end ViveProofs.Divergence
