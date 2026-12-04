-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Checking.Decision
import ViveProofs.Effects.Link.Identity

/-! A successfully admitted ordinary frontend supplies a
    principal typing of its linked declarations. Restoration
    gives distinct procedure names. The source profile then
    depends only on written annotations and lexical forms. -/
namespace ViveProofs.Inference.Bodies.Checking
open Vive.Surface Vive.Surface.Elaboration Unification

open Inference.Templates (schema)
open Declarations (ResultFor)

def SyntaxOnly (s : Headers.Schema) (work : Array Work) (replacements := false) := Setup.OrdinaryAnswers s.env (Setup.Declared s) ∧ Syntax s work replacements

theorem checked (ok : checkPrepared units env ext pub = .ok out) (src : Profile (schema units env) (workList units) replacements) :
    ResultFor units env out :=
  Output.exact_table ok (fun _ _ hit => hit) (Output.checked_with ok (verifies src.plain))

theorem checked_policy (ok : checkPrepared units env ext pub = .ok out) (src : Profile (schema units env) (workList units) replacements) :
    Accepts (schema units env) (workList units) ext := by
  obtain ⟨ts,rows,z,collect_,run⟩ := Setup.actual ok
  cases Except.ok.inj (collect_.symm.trans (Inference.Templates.prepared_schemes ok).1)
  exact sound src.plain run

def Result (units : Array (String × ParsedModule)) (env : TypeEnv) (ext : Std.HashSet String) (out : CheckedModule) :=
  Accepts (schema units env) (workList units) ext ∧ ResultFor units env out

theorem admits (ok : Effects.Admits units ext pub out) :
    ∃ env raw, checkPrepared units env ext pub = .ok raw ∧ (∀ {r}, Profile (schema units env) (workList units) r → Result units env ext out) := by
  obtain ⟨env,raw,z,prep,eff,_,same⟩ := ok
  exact ⟨env,raw,prep,fun {_} h => ⟨checked_policy prep h,(checked prep h).transfer eff same⟩⟩

theorem frontend (ok : Frontend.admit graph provider opts = .ok front) (ordinary_ : front.operations = none) :
    let units := front.linked.units
    ∃ env raw, checkPrepared units env {} front.linked.publicDeclarations = .ok raw ∧
      (∀ {r}, Profile (schema units env) (workList units) r → Result units env {} front.checked) :=
  admits (Effects.ordinary_frontend ok ordinary_)

theorem restored (load : ModuleGraph.restore c docs = .ok graph) (ok : Frontend.admit graph provider opts = .ok front)
    (ordinary_ : front.operations = none) :
    let units := front.linked.units
    ∃ env raw, checkPrepared units env {} front.linked.publicDeclarations = .ok raw ∧
      (∀ {r}, SyntaxOnly (schema units env) (workList units) r → Result units env {} front.checked) := by
  obtain ⟨_,_,expanded,linked,_,units,_⟩ := Effects.prepared_units ok ordinary_
  have distinct := (Effects.Link.linked_distinct (Effects.Link.expanded_identifiers load expanded) linked).unique
  rw [←units] at distinct
  obtain ⟨env,raw,prep,p⟩ := frontend ok ordinary_
  exact ⟨env,raw,prep,fun {_} ⟨a,s⟩ => p ⟨distinct,a,s⟩⟩

end ViveProofs.Inference.Bodies.Checking
