-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Decision
import ViveProofs.Inference.Bodies.Occurrences.Rows.Transfer

/-! A successful ordinary frontend delivers the unique
    source signature table and the independently
    determined occurrence report for each declaration. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (Schema)
open Inference.Templates (Input schema)
open Checking (Profile SyntaxOnly)

structure ResultFor (s : Schema) (work : Array Work) (ext : Std.HashSet String) (out : CheckedModule) : Prop where
  accepted : Accepts s work ext
  types : Output.Exact s work (Setup.Declared s) out
  reports : Delivered s work out.functions

def Result (src : Array Input) (env : TypeEnv) := ResultFor (schema src env) (workList src)

theorem checked (ok : checkPrepared units env ext pub = .ok out) (src : Checking.Profile (schema units env) (workList units) r) :
    Result units env ext out := by
  obtain ⟨_,_,_,run,emit_⟩ := Output.checked_rows ok (Checking.verifies src.plain)
  have h := delivered src.plain run emit_
  exact ⟨⟨Checking.checked_policy ok src,h.complete⟩,Checking.checked ok src,h⟩

theorem verified (form : Finalization.Profile src env r) (ok : checkPrepared src env ext pub = .ok out) :
    ResultFor (Finalization.plan src env) (workList src) ext out := by
  have eq : schema src env = Finalization.plan src env := by simp [schema,form.1.empty,Finalization.plan]
  rw [←eq]
  exact checked ok (eq.symm ▸ form.2)

theorem ResultFor.transfer (h : ResultFor s ws ext m) (eff : Vive.Surface.Effects.check m pub = .ok z)
    (same_ : Effects.Same z out) : ResultFor s ws ext out :=
  ⟨h.accepted,h.types.transfer eff same_,h.reports.transfer ((Effects.admitted_bodies eff).trans same_.bodies)⟩

theorem admits (ok : Effects.Admits units ext pub out) :
    ∃ env raw, checkPrepared units env ext pub = .ok raw ∧
      (∀ {r}, Checking.Profile (schema units env) (workList units) r → Result units env ext out) := by
  obtain ⟨env,raw,z,prep,eff,_,same_⟩ := ok
  exact ⟨env,raw,prep,fun {_} h => ResultFor.transfer (checked prep h) eff same_⟩

theorem frontend (ok : Frontend.admit graph provider opts = .ok front) (ordinary_ : front.operations = none) :
    let units := front.linked.units
    ∃ env raw, checkPrepared units env {} front.linked.publicDeclarations = .ok raw ∧
      (∀ {r}, Checking.Profile (schema units env) (workList units) r → Result units env {} front.checked) :=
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

end ViveProofs.Inference.Bodies.Occurrences.Rows
