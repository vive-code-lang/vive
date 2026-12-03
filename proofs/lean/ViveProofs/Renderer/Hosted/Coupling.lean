-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Hosted.Service

/-!
# Bisimulation of synchronous C services

A step either stays inside both machines or presents the same
request and relates the continuations for every possible reply.
The service can be a function or a relation on host states.
-/
namespace ViveProofs.Renderer.Coupling
open Vive.C.Scalar
open Foreign (Query BlockEffect Dispatch Host Service Trace)

inductive Joint (rel : α → β → Prop) : BlockEffect α → BlockEffect β → Prop where
  | pure (paired : rel s t) : Joint rel (.pure s) (.pure t)
  | query {q : Query α} {q' : Query β} (name : q.symbol = q'.symbol) (args : q.arguments = q'.arguments)
      (after_ : ∀ reply, rel (q.resume reply) (q'.resume reply)) : Joint rel (.query q) (.query q')

abbrev Swapped (rel : α → β → Prop) := fun b a => rel a b

variable {rel : α → β → Prop} {f : Dispatch α} {g : Dispatch β}
variable {host : Host σ} {a : BlockEffect α} {b : BlockEffect β}

theorem Joint.swap (j : Joint rel a b) : Joint (Swapped rel) b a := by
  cases j with
  | pure next => exact .pure next
  | query name args next => exact .query name.symm args.symm next

theorem forward (same : Joint rel a b) (fired : Foreign.Step host a s next final) :
    ∃ out, Foreign.Step host b s out final ∧ rel next out := by
  cases fired with
  | pure eq =>
    cases eq; cases same
    rename_i after_
    exact ⟨_,.pure rfl,after_⟩
  | query eq response =>
    cases eq; cases same
    rename_i q name args after_
    rw [name,args] at response
    exact ⟨_,.query rfl response,after_ _⟩

theorem backward (same : Joint rel a b) (fired : Foreign.Step host b s next final) :
    ∃ out, Foreign.Step host a s out final ∧ rel out next := forward same.swap fired

abbrev Corresponds (rel : α → β → Prop) (f : Dispatch α) (g : Dispatch β) :=
  ∀ {x y}, rel x y → Option.Rel (Joint rel) (f x) (g y)

theorem Corresponds.swap (eq : Corresponds rel f g) : Corresponds (Swapped rel) g f := by
  intro x y pair
  have same := eq pair
  generalize f y = left at same ⊢
  generalize g x = right at same ⊢
  cases same with
  | none => exact .none
  | some next => exact .some next.swap

theorem trace (eq : Corresponds rel f g) (start : rel x y) (path : Trace f host x st out final) :
    ∃ other, Trace g host y st other final ∧ rel out other := by
  induction path generalizing y with
  | refl => exact ⟨_,.refl,start⟩
  | step hit taken more ih =>
    have same := eq start
    rw [hit] at same
    generalize issued : g y = next at same
    cases same with
    | some agreed =>
      obtain ⟨_,go,related⟩ := forward agreed taken
      obtain ⟨_,ran,seen⟩ := ih related
      exact ⟨_,.step issued go ran,seen⟩

theorem drive (eq : Corresponds rel f g) (start : rel x y) (service : Service σ)
    (ran : Foreign.drive f service n (x,st) = (out,final)) :
    ∃ other, Foreign.drive g service n (y,st) = (other,final) ∧ rel out other := by
  induction n generalizing x y st with
  | zero => cases ran; exact ⟨y,rfl,start⟩
  | succ n ih =>
    have both := eq start
    unfold Foreign.drive at ran ⊢
    generalize f x = left at both ran
    generalize g y = right at both ⊢
    cases both with
    | none => cases ran; exact ⟨y,rfl,start⟩
    | @some a b next =>
      cases fired : a.run service st with
      | mk s u =>
        obtain ⟨t,go,related⟩ := forward next (Hosted.replay_step.mpr fired)
        simp only [fired] at ran
        simp only [Hosted.replay_step.mp go]
        exact ih related ran

end ViveProofs.Renderer.Coupling
