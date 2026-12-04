-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Declarations.Conservative
import ViveProofs.Inference.Bodies.Output.Frontend

/-! A group whose declarations and bodies admit the principal
    source derivation reaches the shared closure. Under a
    compatible typing the actual inference decision and the
    returned table use the written header family alone. -/
namespace ViveProofs.Inference.Bodies.Declarations
open Vive.Surface Vive.Surface.Elaboration Unification

open Headers (specification LegalHeaders)
open Setup (Computes Declared)
open Inference.Templates (schema)

def Ready (s : Headers.Schema) (work : Array Work) := Setup.Profile s work (Proposal s work)

variable {work : Array Work} {env : TypeEnv} {ts : Headers.Templates}
variable (p : Program (specification work env ts) work) (ready : Ready (specification work env ts) work)
include p ready

theorem computes_iff (input : Compatible (specification work env ts) work) :
    (∃ rows z, Computes work env ext ts rows z) ↔ LegalHeaders work env ext ∧ Admissible (specification work env ts) work := by
  rw [Setup.computes_iff (supplies p input) ready,decision]

theorem positions (input : Compatible (specification work env ts) work) (run : Computes work env ext ts rows z) :
    Setup.Known z = Required (specification work env ts) work := by rw [Setup.principal (supplies p input) ready run,position]

theorem complete (legal : LegalHeaders work env ext) (type_ : Admissible (specification work env ts) work) :
    ∃ rows z, Computes work env ext ts rows z ∧ Setup.Known z = Required (specification work env ts) work := by
  obtain ⟨rows,z,run⟩ := (computes_iff p ready type_.compatible).mpr ⟨legal,type_⟩
  exact ⟨rows,z,run,positions p ready type_.compatible run⟩

omit p ready

def Profile (units : Array (String × ParsedModule)) (env : TypeEnv) :=
  let s := schema units env
  let ws := workList units
  SharedBodies s ws ∧ Ready s ws

theorem Profile.program (h : Profile units env) : Program (schema units env) (workList units) :=
  from_units h.2.distinct.unique h.1

def ResultFor (units : Array (String × ParsedModule)) (env : TypeEnv) :=
  Output.Exact (schema units env) (workList units) (Declared (schema units env))

theorem checked (ok : checkPrepared units env ext pub = .ok out) (h : Profile units env)
    (inp : Compatible (schema units env) (workList units)) : ResultFor units env out :=
  output.mp (Output.exact_table ok includes (Output.checked ok (supplies h.program inp) h.2))

theorem frontend (ok : Frontend.admit graph provider opts = .ok front) (ordinary : front.operations = none) :
    let units := front.linked.units
    ∃ env m, checkPrepared units env {} front.linked.publicDeclarations = .ok m ∧
      (Profile units env → Compatible (schema units env) (workList units) → ResultFor units env front.checked) := by
  obtain ⟨env,m,z,prep,eff,_,same⟩ := Effects.ordinary_frontend ok ordinary
  exact ⟨env,m,prep,fun h inp => (checked prep h inp).transfer eff same⟩

theorem family (h : ResultFor units env out) :
    (∃ ρ, Joint (schema units env) (workList units) ρ) ∧ ∀ ρ, Joint (schema units env) (workList units) ρ →
      table (schema units env) ρ = Output.ofEnv out.types :=
  ⟨compatible_iff.mpr ⟨_,(h.table _).mpr rfl⟩,fun _ j => (h.table _).mp (typing_iff.mpr ⟨_,j,rfl⟩)⟩

end ViveProofs.Inference.Bodies.Declarations
