-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Joint
import ViveProofs.Inference.Bodies.Setup.Source
import ViveProofs.Inference.Headers.Guarded.Principal

/-! After discovery supplies every parameter and result,
    every incoming model agrees on the nominal
    procedure table. The field receiver can therefore
    be checked before the body's remaining equations. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema specification)
open Setup (Answer Extends Environments Known Installation Distinct OrdinaryAnswers)

def Total (s : Schema) (answer : Answer) :=
  ∀ key plan, s.plans key = some plan → ∀ i ≤ plan.inputs.length, ∃ t, answer (key,i) t

theorem Total.fixed (h : Total s answer) (p : Environments s answer w) (q : Environments s answer v) : w = v := by
  obtain ⟨ρ,a,rfl⟩ := p
  obtain ⟨τ,b,rfl⟩ := q
  have same : Headers.assignment s.plans ρ = Headers.assignment s.plans τ := by
    funext k
    unfold Headers.assignment
    cases lookup : s.plans k with
    | none => rfl
    | some plan =>
      have eq (i) (bound : i ≤ plan.inputs.length) : ρ (k,i) = τ (k,i) := by
        obtain ⟨t,got⟩ := h k plan lookup i bound
        exact (a _ _ got).trans (b _ _ got).symm
      change some (Headers.ground ρ k plan) = some (Headers.ground τ k plan)
      congr 1
      unfold Headers.ground
      rw [eq _ (Nat.le_refl _)]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i l r
        have lim : i < plan.inputs.length := by simpa using l
        simp [eq i (Nat.le_of_lt lim)]
  unfold Setup.incoming
  rw [same]

def Available (s : Schema) (answer : Answer) (n : Token) := (constructor? s.env n.text).isSome ∨ Setup.Available s answer n

structure Source (s : Schema) (ws : Array Work) (answer : Answer) : Prop where
  distinct : Distinct ws
  layout : Layout s.env
  total : Total s answer
  ordinary : OrdinaryAnswers s.env answer
  headers : ∀ w ∈ ws, ∃ ty, Persistence.ReadyWith s.env answer w ty
  bodies : ∀ w ∈ ws, Syntax s.env (Available s answer) w

variable {work : Array Work} {ts : Headers.Templates} {env : TypeEnv} {answer : Answer}
variable (prep : prepare work env ext ts = .ok checker) (ins : Installation checker.problem z) (ans : Known z = answer)
include prep ins ans

theorem Total.uniform (h : Total (specification work env ts) answer) : Uniform z := by
  intro σ τ p q
  have world_ (σ) (m : Model z.store σ) : Environments (specification work env ts) answer (world z σ) := by
    rw [←Setup.alternatives prep ins ans]
    exact ⟨σ,m,rfl⟩
  exact h.fixed (world_ σ p) (world_ τ q)

theorem profile (s : Source (specification work env ts) work answer) :
    Profile env (Available (specification work env ts) answer) z work := by
  refine ⟨⟨Setup.environment prep ins,s.layout,?_,(s.total.uniform prep ins ans).table⟩,?_⟩
  · refine ⟨⟨Setup.ready prep ins s.distinct ans s.ordinary,Setup.allocated prep ins,?_⟩,Setup.settled prep ins⟩
    intro n ⟨use,none_⟩
    obtain h | h := use
    · change (constructor? env n.text).isSome = true at h
      rw [none_] at h
      cases h
    · exact Setup.callable prep ins ans h
  · intro w mem
    obtain ⟨t,h⟩ := s.headers w mem
    obtain ⟨f,ok⟩ := Setup.active prep ins ans s.distinct.unique mem h
    exact ⟨⟨f,t,ok⟩,s.bodies w mem⟩

end ViveProofs.Inference.Bodies.Records
