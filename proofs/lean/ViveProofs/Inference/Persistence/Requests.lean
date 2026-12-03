-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Solver

/-! Every generated specialization request is tied to the numeric
    restriction on its own variable. Arguments can generate further
    requests while that restriction remains in the shared store. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

def Required (q : Problem) (r : TemplateCall) := ∃ path, (path, Constraint.numeric r.site r.variable) ∈ q.constraints

def HasRequirements (q : Problem) := ∀ r ∈ q.templateCalls, Required q r

structure Carries (q z : Problem) : Prop where
  binder : z.binder? = q.binder?
  included : ∀ c ∈ q.constraints, c ∈ z.constraints
  requests : HasRequirements q → HasRequirements z

def requestState (q : Problem) := (q.binder?, q.constraints, q.templateCalls)

theorem Carries.fixed (eq : requestState z = requestState q) : Carries q z := by
  simp only [requestState, Prod.mk.injEq] at eq
  exact ⟨eq.1, by simp [eq.2.1], by simp [HasRequirements, Required, eq.2.1, eq.2.2]⟩

theorem Carries.then (h : Carries q z) (k : Carries z u) : Carries q u :=
  ⟨k.binder.trans h.binder, fun _ mem => k.included _ (h.included _ mem), fun a => k.requests (h.requests a)⟩

theorem Required.grow (h : Required q r) (k : Carries q z) : Required z r :=
  let ⟨path, mem⟩ := h
  ⟨path, k.included _ mem⟩

def demanded (q : Problem) (c : Constraint) := {q with constraints := q.constraints.push (q.path,c)}

theorem Carries.demanded (q : Problem) (c : Constraint) : Carries q (demanded q c) := by
  have kept (x) (h : x ∈ q.constraints) : x ∈ (Persistence.demanded q c).constraints := Array.mem_push.mpr (.inl h)
  exact ⟨rfl, kept, fun valid r m => let ⟨path, mem⟩ := valid r m; ⟨path, kept _ mem⟩⟩

theorem required (q : Problem) (req : TemplateCall) : Required (demanded q (.numeric req.site req.variable)) req :=
  ⟨q.path, Array.mem_push.mpr (.inr rfl)⟩

def posted (q : Problem) (req : TemplateCall) :=
  {q with templateCalls := q.templateCalls.push req, calls := q.calls.insert req.template.text}

theorem Carries.posted (req : Required q r) : Carries q (posted q r) := by
  refine ⟨rfl, fun _ h => h, ?_⟩
  intro prior request mem
  rcases Array.mem_push.mp mem with earlier | rfl
  · exact prior _ earlier
  · exact req

end ViveProofs.Inference.Persistence
