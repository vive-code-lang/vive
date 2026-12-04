-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Setup.Installed
import ViveProofs.Inference.Bodies.Group.Header

/-! The entering ground environments are determined by declaration
    positions, with all choices for the still-open inputs. -/
namespace ViveProofs.Inference.Bodies.Setup
open Vive.Surface Vive.Surface.Elaboration Unification

def ofGround (g : Headers.Ground) : Contract := ⟨Headers.types g,g.result⟩

def incoming (plans : Headers.Index) (ρ : Headers.Family) : World :=
  { locals := fun _ => none
    procedures := fun k => (Headers.assignment plans ρ k).map ofGround
    introduced := fun _ => false
    indices := fun _ => false
    depth := 0 }

def Environments (s : Headers.Schema) (answer : Answer) (w : World) :=
  ∃ ρ, Extends answer ρ ∧ incoming s.plans ρ = w

private theorem value (σ : Assignment) (f : Signature) : ofGround (Headers.read σ f) = contract σ f := by
  simp [ofGround,Headers.read_types,Discovery.actualTypes,contract,Headers.read,Headers.types,Function.comp_def]

theorem initial (rep : Headers.Realizes q σ ρ) :
    Group.initial (world q σ) = incoming (Headers.index q) ρ := by
  unfold incoming
  rw [←rep.values]
  unfold Group.initial world
  congr 1
  funext k
  unfold Headers.values
  cases hit : q.signatures[k]? <;> simp [value,hit]

theorem installed_world (h : Installation q z) : world z = world q := by rw [h.state]; rfl

def Blank (q : Problem) := q.locals = {} ∧ q.scope = {} ∧ q.inside = 0

theorem clean (h : Blank q) : Group.initial (world q σ) = world q σ := by
  obtain ⟨empty,scope,depth⟩ := h
  unfold Group.initial world
  rw [scope,depth]
  congr 1 <;> funext k <;> simp [named,empty]

theorem blank (ok : prepare work env ext ts = .ok checker) : Blank checker.problem := by
  have st := (Headers.prepared ok).same
  have names := congrArg Problem.locals st
  have scope := congrArg Problem.scope st
  have depth := congrArg Problem.inside st
  exact ⟨names,scope,depth⟩

theorem projection (ok : prepare work env ext ts = .ok checker) (installed : Installation checker.problem z)
    (rep : Headers.Realizes checker.problem σ ρ) : world z σ = incoming (Headers.planned work env) ρ := by
  rw [installed_world installed,←clean (blank ok),initial rep,(Headers.prepared ok).rows]

theorem alternatives {fixed : Answer} (ok : prepare work env ext ts = .ok checker) (installed : Installation checker.problem z)
    (answer : Known z = fixed) :
    Alternatives z (world z) = Environments (Headers.specification work env ts) fixed := by
  funext w
  apply propext
  subst fixed
  constructor
  · rintro ⟨σ,model,rfl⟩
    have rep := Headers.projection checker.problem σ
    exact ⟨_,installed.extends_ model rep,(projection ok installed rep).symm⟩
  · rintro ⟨ρ,allow,rfl⟩
    obtain ⟨σ,model,rep⟩ := installed.realize (Headers.prepared ok).catalog allow
    exact ⟨σ,model,projection ok installed rep⟩

end ViveProofs.Inference.Bodies.Setup
