-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Output.Body
import ViveProofs.Effects.Frontend

/-! Effect admission and ownership annotations preserve the
    type table and the positional typing of each returned row.
    The ordinary frontend therefore exposes the principal table. -/
namespace ViveProofs.Inference.Bodies.Output
open Vive.Surface Vive.Surface.Elaboration Unification

open Inference.Templates (schema)
open Effects (bodyView SameBodies)

theorem Contracts.transfer (h : Contracts work answer a.functions) (same : SameBodies a b) :
    Contracts work answer b.functions := by
  constructor
  · have eq := congrArg (fun (fs : Array CheckedFunction) => fs.toList.map location) same
    simp only [Array.toList_map,List.map_map] at eq
    exact eq.symm.trans h.aligned
  · intro w mem f row key
    obtain ⟨g,hit,eq⟩ := same.symm.member row
    have name := (Effects.body_fields eq).1
    have params := congrArg CheckedFunction.params eq
    change g.params = f.params at params
    rw [←params]
    exact h.labels w mem g hit (by rw [name]; exact key)
  · intro f row i t
    obtain ⟨g,hit,eq⟩ := same.symm.member row
    have name := (Effects.body_fields eq).1
    have fields := congrArg Persistence.positions eq
    change Persistence.positions g = Persistence.positions f at fields
    rw [←name,←fields]
    exact h.positions g hit i t

theorem final_table (eff : Vive.Surface.Effects.check m pub = .ok z) (same : Effects.Same z out) :
    ofEnv out.types = ofEnv m.types := by
  have ps (k : String) : out.types.signatures[k]?.map signature = m.types.signatures[k]?.map signature := by
    rw [←same.signatures,Effects.signatures eff]
    cases m.types.signatures[k]? with
    | none => rfl
    | some f =>
      change some (signature (ViveProofs.Effects.updated m k f)) = some (signature f)
      unfold ViveProofs.Effects.updated
      split <;> rfl
  exact congrArg (fun table => {ofEnv m.types with procedures := table}) (funext ps)

theorem Exact.transfer (h : Exact s work answer m) (eff : Vive.Surface.Effects.check m pub = .ok z)
    (same : Effects.Same z out) : Exact s work answer out :=
  ⟨⟨h.contracts.1,h.contracts.2.transfer ((Effects.admitted_bodies eff).trans same.bodies)⟩,by
    rw [final_table eff same]; exact h.table⟩

def ResultFor (units : Array (String × ParsedModule)) (env : TypeEnv) := Exact (schema units env) (workList units) (proposed units env)

theorem admission (ok : Effects.Admits units ext pub out) :
    ∃ env m, checkPrepared units env ext pub = .ok m ∧ (Profile units env → ResultFor units env out) := by
  obtain ⟨env,m,z,prep,eff,_,same⟩ := ok
  exact ⟨env,m,prep,fun h => (unique prep h).transfer eff same⟩

theorem frontend (ok : Frontend.admit graph provider opts = .ok front) (ordinary : front.operations = none) :
    let units := front.linked.units
    ∃ env m, checkPrepared units env {} front.linked.publicDeclarations = .ok m ∧
      (Profile units env → ResultFor units env front.checked) :=
  admission (Effects.ordinary_frontend ok ordinary)

theorem program (ok : checkProgram units imports = .ok out) :
    ∃ env, Elaboration.environment units imports = .ok env ∧ (Profile units env → ResultFor units env out) := by
  obtain ⟨env,init,checked_⟩ := Vive.Core.Result.bind_ok ok
  exact ⟨env,init,unique checked_⟩

end ViveProofs.Inference.Bodies.Output
