-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.DiscoveryRules.Decision
import ViveProofs.Effects.Link.Identity

/-! From restored sources, the actual frontend returns
    the uniquely typed signature table selected by
    all lexical bodies and their conversion contexts. -/
namespace ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema LegalHeaders)
open Setup (Declared)
open Inference.Templates (schema)

def Exact (s : Schema) (ws : Array Work) (ext : Std.HashSet String) (out : CheckedModule) :=
  LegalHeaders ws s.env ext ∧ Groups.Exact s ws (Declared s) out

abbrev ResultFor (units) (env : TypeEnv) := Exact (schema units env) (workList units)

theorem checkPrepared_table (ok : checkPrepared units env ext pub = .ok out) (p : Profile (schema units env) (workList units)) :
    ResultFor units env ext out := by
  have proof_ : Groups.Produces (workList units) env (Inference.Templates.schemes env units) (Declared (schema units env)) := produces p.from_units
  obtain ⟨_,_,_,run,_⟩ := Output.checked_rows_from ok (fun h => (proof_ h).empty)
  exact ⟨(sound p.from_units run).1,Groups.checked proof_ (fun _ _ x => x) ok⟩

theorem checkProgram_table (ok : checkProgram units imports = .ok out) :
    ∃ env, Elaboration.environment units imports = .ok env ∧
      (Profile (schema units env) (workList units) → ResultFor units env {} out) := by
  obtain ⟨env,init,pass⟩ := Vive.Core.Result.bind_ok ok
  exact ⟨env,init,checkPrepared_table pass⟩

theorem frontend (ok : Frontend.admit graph provider opts = .ok front) (ordinary_ : front.operations = none) :
    let units := front.linked.units
    ∃ env raw_, checkPrepared units env {} front.linked.publicDeclarations = .ok raw_ ∧
      (Profile (schema units env) (workList units) → ResultFor units env {} front.checked) := by
  obtain ⟨env,m,z,prep,eff,_,same_⟩ := Effects.ordinary_frontend ok ordinary_
  refine ⟨env,m,prep,fun p => ?_⟩
  obtain ⟨legal,rest⟩ := checkPrepared_table prep p
  exact ⟨legal,rest.transfer eff same_⟩

theorem restored (load : ModuleGraph.restore c docs = .ok graph) (ok : Frontend.admit graph provider opts = .ok front)
    (ordinary_ : front.operations = none) :
    let units := front.linked.units
    ∃ env raw_, checkPrepared units env {} front.linked.publicDeclarations = .ok raw_ ∧
      (Grammar (schema units env) (workList units) → ResultFor units env {} front.checked) := by
  obtain ⟨_,_,expanded,linked,_,units,_⟩ := Effects.prepared_units ok ordinary_
  have distinct := (Effects.Link.linked_distinct (Effects.Link.expanded_identifiers load expanded) linked).unique
  rw [←units] at distinct
  obtain ⟨env,m,prep,p⟩ := frontend ok ordinary_
  exact ⟨env,m,prep,fun src => p ⟨src,distinct⟩⟩

end ViveProofs.Inference.Bodies.Conversions.DiscoveryRules
