-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Problem

/-! A body retains each pending restriction until its batch is solved.
    Every new specialization request carries a numeric restriction on
    its own variable, even when its arguments generate further requests. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

def Required (q : Problem) (r : TemplateCall) := ∃ path, (path, Constraint.numeric r.site r.variable) ∈ q.constraints

structure Carries (q z : Problem) : Prop where
  binder : z.binder? = q.binder?
  included : ∀ c ∈ q.constraints, c ∈ z.constraints
  requests : ∀ r ∈ z.templateCalls, r ∈ q.templateCalls ∨ Required z r

def requestState (q : Problem) := (q.binder?, q.constraints, q.templateCalls)

theorem Carries.fixed (eq : requestState z = requestState q) : Carries q z := by
  simp only [requestState, Prod.mk.injEq] at eq
  exact ⟨eq.1, by simp [eq.2.1], fun _ mem => .inl (eq.2.2 ▸ mem)⟩

theorem Required.grow (h : Required q r) (k : Carries q z) : Required z r :=
  let ⟨path, mem⟩ := h
  ⟨path, k.included _ mem⟩

theorem Carries.then (h : Carries q z) (k : Carries z u) : Carries q u := by
  refine ⟨k.binder.trans h.binder, fun _ mem => k.included _ (h.included _ mem), ?_⟩
  intro r mem
  rcases k.requests r mem with prior | added
  · exact (h.requests r prior).imp_right (·.grow k)
  · exact .inr added

def demanded (q : Problem) (c : Constraint) := {q with constraints := q.constraints.push (q.path,c)}

theorem Carries.demanded (q : Problem) (c : Constraint) : Carries q (demanded q c) := by
  exact ⟨rfl, fun _ mem => Array.mem_push.mpr (.inl mem), fun _ mem => .inl mem⟩

theorem required (q : Problem) (req : TemplateCall) : Required (demanded q (.numeric req.site req.variable)) req :=
  ⟨q.path, Array.mem_push.mpr (.inr rfl)⟩

def posted (q : Problem) (req : TemplateCall) :=
  {q with templateCalls := q.templateCalls.push req, calls := q.calls.insert req.template.text}

theorem Carries.posted (req : Required q r) : Carries q (posted q r) := by
  refine ⟨rfl, fun _ h => h, ?_⟩
  intro request mem
  rcases Array.mem_push.mp mem with earlier | rfl
  · exact .inl earlier
  · exact .inr req

end ViveProofs.Inference.Persistence
