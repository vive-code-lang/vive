-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Order
import ViveProofs.Concurrency.Interference.Full.Local

/-! A transition that uses only a worker's frame can be moved to
    the beginning of every completing order. While a sibling advances,
    the same local transition remains available. This permits a
    partial order reduction for sets of terminal observations. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

open Scheduler (visit)
open Interference (Source Priority)
open Interference.Full (Stock Handler Included IndependentFrom Free Reached)

def Safe (c : Source) := ∀ {t w}, Reached c (t,w) → Interference.Full.Safe t

def Prefer (c : Source) (f : Handler World) (x y : Stock) :=
  Reached c x ∧ Vive.Compiler.Correspondence.Scheduling.phase x.1 = .live ∧ ∃ i, visit f i x.2 x.1 = .ok y

private theorem parallel {f g : Handler World} (h : ∀ a, Free f a) (w : World) (t : Task) :
    IndependentFrom f g w t ∧ IndependentFrom g f w t := by
  induction t with
  | active | returned => exact ⟨True.intro,True.intro⟩
  | joining _ _ _ _ _ l r =>
    refine ⟨⟨l.1,r.1,?_⟩,⟨l.2,r.2,?_⟩⟩
    · intro _ _ a b _ _ _ _ _ _ one two
      cases one.symm.trans (h a one w)
      exact ⟨_,two,h a one _⟩
    · intro _ _ a b _ _ _ _ _ _ one two
      cases two.symm.trans (h b two w)
      exact ⟨_,h b two _,one⟩

theorem priority {c : Source} (guard : Safe c) (sub : Included f (productive c.graph c.cfg c.policy)) (local_ : ∀ a, Free f a) :
    Priority (Prefer c f) (Edge c) := by
  rintro ⟨t,w⟩ ⟨u,n⟩ ⟨v,z⟩ ⟨seen,_,i,one⟩ ⟨_,_,j,two⟩
  have pa := seen.next (step_iff.mp (sub.visit one)).1
  have pb := seen.next (step_iff.mp two).1
  obtain ⟨left,right⟩ := parallel (g := productive c.graph c.cfg c.policy) local_ w t
  rcases Interference.Full.rectangle sub one two left right (guard pa) (guard pb) with ⟨rfl,rfl⟩ | ⟨lu,lv,t,m,a,b⟩
  · exact .inl rfl
  · exact .inr ⟨(t,m),⟨pa,lu,j,a⟩,pb,lv,i,b⟩

end ViveProofs.Concurrency.Communication
