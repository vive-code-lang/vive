-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Iteration
import ViveProofs.Inference.Bodies.Checking.Initial

/-! The worklist starts with declared properties only.
    Reading its signature cells as source positions yields
    precisely the lexical environments of the written
    signature family, including imported contracts. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (context)
open Headers (specification preparedLanguage)

variable {work : Array Work} {env : TypeEnv} {ts : Headers.Templates} {checker : BodyChecker}
variable (prep : prepare work env ext ts = .ok checker) (form : Checking.Plain (specification work env ts) work r)
include prep

theorem input : Input (Checking.Allowed (specification work env ts)) (PrivateInputs.context checker.problem) := by
  have cat := (Headers.prepared prep).catalog
  exact ⟨cat.frame.valid.bounded,cat.headers,by simp [PrivateInputs.context,Discovery.Locals],by simp [BoundedEdges,edges,PrivateInputs.context,Discovery.Replacement.Scoped],
    fun _ => Checking.selected prep⟩

include form in
theorem catalog : Catalog (Checking.Allowed (specification work env ts)) (preparedLanguage checker.problem) work := by
  intro w hit
  obtain ⟨xs,where_,forms⟩ := form.1.body w hit
  obtain ⟨f,sig,layout⟩ := Headers.prepared_row prep form.1.distinct.unique hit
  exact ⟨xs,f,form.2 _ (Array.mem_toList.mpr hit),where_,sig,Setup.labels layout,script forms⟩

theorem scope (rep : Headers.Realizes checker.problem σ ρ) :
    frame (preparedLanguage checker.problem) σ = Declarations.table (specification work env ts) ρ := by
  change Group.initial (world checker.problem σ) = Setup.incoming (Headers.planned work env) ρ
  rw [Setup.initial rep,(Headers.prepared prep).rows]

theorem reference (rep : Headers.Realizes checker.problem σ ρ) :
    joint (preparedLanguage checker.problem) work σ ↔ ∀ w ∈ work, ∃ ds, Declarations.Procedure (specification work env ts) w ρ ds := by
  unfold joint requirement
  rw [scope prep rep]
  have eq : (preparedLanguage checker.problem).calls.env = env := (Headers.prepared prep).env
  rw [eq]
  rfl

theorem realizes (h : Declarations.Joint (specification work env ts) work ρ) :
    ∃ σ, Solves (PrivateInputs.context checker.problem) work σ ∧ Headers.Realizes checker.problem σ ρ := by
  have info := Headers.prepared prep
  obtain ⟨σ,m,rep⟩ := info.catalog.realize (by rw [info.rows]; exact h.1)
  exact ⟨σ,⟨m,(reference prep rep).mpr h.2⟩,rep⟩

theorem solution (m : Solves (PrivateInputs.context checker.problem) work σ) :
    ∃ ρ, Declarations.Joint (specification work env ts) work ρ ∧ Headers.Realizes checker.problem σ ρ := by
  have rep := Headers.projection checker.problem σ
  have fam := rep.respects (Headers.prepared prep).catalog.frame m.1
  rw [(Headers.prepared prep).rows] at fam
  exact ⟨_,⟨fam,(reference prep rep).mp m.2⟩,rep⟩

theorem required (found : Headers.reference checker.problem a = some i) :
    Required (PrivateInputs.context checker.problem) work i t ↔ Declarations.Required (specification work env ts) work a t := by
  have pos : Headers.slot (specification work env ts).plans a = some (Headers.raw checker.problem.store i) := by
    rw [←Headers.prepared_schema prep]
    exact (Headers.reference_iff ..).mpr ⟨i,found,rfl⟩
  rw [Declarations.forced pos]
  constructor
  · intro h ρ m
    obtain ⟨σ,sol,rep⟩ := realizes prep m
    exact (rep _ _ found).symm.trans (h σ sol)
  · intro h σ sol
    obtain ⟨ρ,m,rep⟩ := solution prep sol
    exact (rep _ _ found).trans (h ρ m)

end ViveProofs.Inference.Bodies.Replacements
