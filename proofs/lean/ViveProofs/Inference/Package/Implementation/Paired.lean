-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Implementation.Table
import ViveProofs.Inference.Package.Implementation.Forwarding
import ViveProofs.Inference.Persistence.Table

/-! The final ABI environment and the actual checked rows
    agree on their ordered input types and results. Forwarding
    uses the original declaration's labels when a target has
    a separate implementation. -/

namespace ViveProofs.Inference.Package.Implementation

open Vive.Surface

open Vive.Surface.Package
open ViveProofs.Effects.Package

theorem Agreement.labels (h : Agreement s m f logical physical ls) :
    logical.params.map Prod.fst = Implementation.labels f.params := by
  unfold Implementation.labels
  apply Array.ext (by simp [h.header.parameters.1])
  intro i a b
  rw [Array.getElem_map,Array.getElem_map]
  exact (h.header.parameters.2 i _ _).1.symm

theorem Table.row {checked : CheckedModule} (h : Table s imported checked.types) (admit : Effects.Admits units ext pub checked)
    (owner : Known s m) (decl : m.members[n]? = some f)
    (mem : worker ∈ checked.functions) (name : worker.decl.name.text = key m n) :
    ∃ logical physical, imported.signatures[key m n]? = some logical ∧ checked.types.signatures[key m n]? = some physical ∧
      Agreement s m f logical physical (loans checked.types (key m n)) ∧ Persistence.MatchesRow worker physical := by
  obtain ⟨logical,physical,reg,got,match_⟩ := h m owner n f decl
  obtain ⟨w,_,_,_,_,src,_,val⟩ := admit.source.inferred mem
  have eq : worker.decl.value = .function w.function := by rw [src,val]
  obtain ⟨sig,typed,e⟩ := Persistence.admitted_listed admit mem eq
  rw [name,got] at typed
  cases Option.some.inj typed
  exact ⟨logical,physical,reg,got,match_,e⟩

theorem prepared_row (run : Preparation.Run i provider keep deps t out) (table : Table i.scope t.imported.env t.checked.env)
    (owner : Known i.scope m) (decl : m.members[n]? = some f) (pipe : t.checked.pipeline = some p)
    (mem : worker ∈ p.checked.functions) (name : worker.decl.name.text = key m n) :
    ∃ logical physical, t.imported.env.signatures[key m n]? = some logical ∧
      p.checked.types.signatures[key m n]? = some physical ∧ Agreement i.scope m f logical physical (loans p.checked.types (key m n)) ∧
        Persistence.MatchesRow worker physical := by
  obtain ⟨_,check_,env⟩ := run.pipeline pipe
  rw [env] at table
  exact table.row check_.admits owner decl mem name

theorem declared_alias (run : Preparation.Run i provider keep deps t out) (table : Table i.scope t.imported.env t.checked.env)
    (local_ : Physical.Present t.sources.sources path d) (one : Physical.Unshadowed t.inputs d)
    (decl : d.value = .function fn) (route : fn.body = .forwarding dest bs) (ground : fn.typeParameters = #[])
    (pub : d.isPublic) (owner : Known i.scope m) (sig_ : m.members[n]? = some f) (callee : dest.text = key m n) :
    ∃ p, t.checked.pipeline = some p ∧ ∃ row ∈ p.checked.functions, ∃ g, row.path = path ∧
      row.decl = {d with value := .function g} ∧ Forwards d.name dest bs (labels f.params) g := by
  obtain ⟨sig,_,hit,_,h⟩ := table m owner n f sig_
  rw [←callee] at hit
  rw [←h.labels]
  exact prepared_alias run local_ one decl route ground pub hit

end ViveProofs.Inference.Package.Implementation
