-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.CheckedSources
import ViveProofs.Effects.Authority

/-! An active package pipeline checks the forwarded source units under
    the exact public scheme set and externally supplied parameters. -/
namespace ViveProofs.Effects.Package.Preparation
open Vive.Surface
open Vive.Surface.Package
open CheckedSources (Units authored supplement external parameters)
open Vive.Core.Result (bind_ok)

def augmented (sources : Units) (headers_ : ImportedTypes) := sources ++ supplement headers_.units (authored sources)

def Independent (p : Pipeline) := ∀ scheme ∈ p.checked.numericSchemes, scheme.calls = #[]

structure Active (scope : Scope) (sources : Units) (headers_ : ImportedTypes) (provider : Option Provider.Catalog)
    (pub : Std.HashSet String) (units : Units) (p : Pipeline) : Prop where
  forwards : resolveForwards (augmented sources headers_) scope headers_.env.signatures = .ok units
  pipeline : Pipeline.checkUnits units headers_.env provider pub (external headers_.env units)
    (externalParams := parameters scope (authored sources)) = .ok p
  independent : Independent p

theorem Active.admits (h : Active s sources declared provider pub units p) :
    Admits units (external declared.env units) pub p.checked := Effects.pipeline h.pipeline

theorem empty_iff :
    CheckedSources.read s #[] headers_ provider pub = .ok out ↔
      ∃ env, Ownership.Signatures.imported headers_.env (parameters s (authored #[])) = .ok env ∧ out = ⟨none,env⟩ := by
  unfold CheckedSources.read
  have flag : (#[] : Units).isEmpty = true := rfl
  simp only [flag,↓reduceIte]
  constructor
  · intro ok
    obtain ⟨env,read,ok⟩ := bind_ok ok
    exact ⟨env,read,(Except.ok.inj ok).symm⟩
  · rintro ⟨env,read,rfl⟩
    rw [read]
    rfl

private theorem independent (p : Pipeline) : p.checked.numericSchemes.find? (!·.calls.isEmpty) = none ↔ Independent p := by
  simp [Independent]

theorem active_iff (present : sources ≠ #[]) :
    CheckedSources.read s sources headers_ provider pub = .ok out ↔
      ∃ units p, Active s sources headers_ provider pub units p ∧ out = ⟨some p,p.checked.types⟩ := by
  have flag : sources.isEmpty = false := by simpa using present
  unfold CheckedSources.read
  simp only [flag,Bool.false_eq_true,↓reduceIte,pure_bind]
  constructor
  · intro ok
    obtain ⟨units,fw,ok⟩ := bind_ok ok
    obtain ⟨p,pipeline,ok⟩ := bind_ok ok
    cases h : p.checked.numericSchemes.find? (!·.calls.isEmpty) <;> rw [h] at ok
    · exact ⟨units,p,⟨fw,pipeline,(independent _).mp h⟩,(Except.ok.inj ok).symm⟩
    · contradiction
  · rintro ⟨units,p,⟨fw,pass,only⟩,rfl⟩
    unfold augmented at fw
    rw [fw]
    simp only [bind,Except.bind,pass,(independent _).mpr only]
    rfl

theorem from_pipeline (ok : CheckedSources.read s sources headers_ provider pub = .ok out) (some_ : out.pipeline = some p) :
    ∃ units, Active s sources headers_ provider pub units p ∧ out.env = p.checked.types := by
  by_cases hit : sources = #[]
  · rw [hit] at ok
    obtain ⟨_,_,rfl⟩ := empty_iff.mp ok
    cases some_
  obtain ⟨units,q,run,rfl⟩ := (active_iff hit).mp ok
  cases Option.some.inj some_
  exact ⟨units,run,rfl⟩

end ViveProofs.Effects.Package.Preparation
