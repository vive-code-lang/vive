-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Annotations.Decision
import ViveProofs.Inference.Bodies.Occurrences.Rows.Transfer

/-! Successful frontend admission gives the selected
    signature table and every unique source report.
    This statement includes both call and conversion
    annotations after constant and ownership passes. -/
namespace ViveProofs.Inference.Bodies.Conversions.Annotations
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema)
open Occurrences.Rows (Rules)
open Inference.Templates (schema)
open Finalization (plan)

structure ResultFor (s : Schema) (ws : Array Work) (ext : Std.HashSet String) (out : CheckedModule) : Prop where
  accepted : Accepts s ws ext
  types : Groups.Exact s ws (Setup.Declared s) out
  reports : Delivered s ws out.functions

def Result (units : Array Inference.Templates.Input) (env : TypeEnv) := ResultFor (schema units env) (workList units)

theorem checked (ok : checkPrepared units env ext pub = .ok out) (p : DiscoveryRules.Profile (schema units env) (workList units)) :
    Result units env ext out := by
  have src := p.from_units
  obtain ⟨_,_,_,run,emit_⟩ := Output.checked_rows_from ok (fun h => (DiscoveryRules.produces src h).empty)
  have items := Rules.delivered (model_iff src run).env (reports src run) run emit_
  exact ⟨⟨DiscoveryRules.sound src run,items.complete⟩,(DiscoveryRules.checkPrepared_table ok p).2,items⟩

theorem verified (p : Profile src env) (ok : checkPrepared src env ext pub = .ok out) :
    ResultFor (plan src env) (workList src) ext out := by
  have eq : schema src env = plan src env := by simp [schema,p.1.empty,plan]
  rw [←eq]
  exact checked ok (eq.symm ▸ p.2)

theorem ResultFor.transfer (h : ResultFor s ws ext m) (eff : Vive.Surface.Effects.check m pub = .ok z)
    (same_ : Effects.Same z out) : ResultFor s ws ext out :=
  ⟨h.accepted,h.types.transfer eff same_,Rules.Delivered.transfer h.reports ((Effects.admitted_bodies eff).trans same_.bodies)⟩

theorem frontend (ok : Frontend.admit graph provider opts = .ok front) (ordinary_ : front.operations = none) :
    let units := front.linked.units
    ∃ env raw, checkPrepared units env {} front.linked.publicDeclarations = .ok raw ∧
      (DiscoveryRules.Profile (schema units env) (workList units) → Result units env {} front.checked) := by
  obtain ⟨env,raw,_,prep,eff,_,same_⟩ := Effects.ordinary_frontend ok ordinary_
  exact ⟨env,raw,prep,fun src => ResultFor.transfer (checked prep src) eff same_⟩

theorem restored (load : ModuleGraph.restore c docs = .ok graph) (ok : Frontend.admit graph provider opts = .ok front)
    (ordinary_ : front.operations = none) :
    let units := front.linked.units
    ∃ env raw, checkPrepared units env {} front.linked.publicDeclarations = .ok raw ∧
      (DiscoveryRules.Grammar (schema units env) (workList units) → Result units env {} front.checked) := by
  obtain ⟨_,_,expanded,linked,_,units,_⟩ := Effects.prepared_units ok ordinary_
  have distinct := (Effects.Link.linked_distinct (Effects.Link.expanded_identifiers load expanded) linked).unique
  rw [←units] at distinct
  obtain ⟨env,raw,prep,p⟩ := frontend ok ordinary_
  exact ⟨env,raw,prep,fun src => p ⟨src,distinct⟩⟩

end ViveProofs.Inference.Bodies.Conversions.Annotations
