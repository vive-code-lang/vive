-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Inspected
import ViveProofs.Effects.Api.Edits.Preserve
import ViveProofs.Effects.Api.Edits.Types

/-! Two ordinary provider-free builds have the same query
    for an explicitly typed entry when their linked value
    declarations and selected written header agree. All
    statement bodies are absent from these projections. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

open Environment.Declarations (groups erase)

structure Agreement (a b : Linked) (n : String) : Prop where
  shapes : groups a.units = groups b.units
  public_ : ∃ sig, Exposes a n sig ∧ Exposes b n sig

theorem Inspected.compares (one : Inspected root p cfg) (two : Inspected root q cfg)
    (same : Agreement p.linked q.linked n) : Preserved (Driver.interface p cfg) (Driver.interface q cfg) (some n) := by
  have types := one.types
  rw [same.shapes,two.types] at types
  have clear := Except.ok.inj types.symm
  have env : Context (Driver.interface p cfg) (Driver.interface q cfg) false :=
    ⟨shapes clear,one.name.trans two.name.symm,one.provider.trans two.provider.symm,rfl,by simp⟩
  obtain ⟨sig,pub,pub'⟩ := same.public_
  obtain ⟨f,selected,field⟩ := one.selects n sig pub
  obtain ⟨g,selected',field'⟩ := two.selects n sig pub'
  apply named env selected selected'
  apply field.header field' clear
  unfold loans
  rw [one.free,two.free]
  simp

theorem restored {p q : Program} (load : ModuleGraph.restore cap docs = .ok graph)
    (produce : Frontend.admit graph none opts = .ok p.toFrontend) (a : p.operations = none)
    (load' : ModuleGraph.restore cap' docs' = .ok graph') (check_ : Frontend.admit graph' none opts' = .ok q.toFrontend)
    (b : q.operations = none) (name : graph.root = graph'.root) (same : Agreement p.linked q.linked n) :
    Preserved (Driver.interface p cfg) (Driver.interface q cfg) (some n) := by
  have left := inspected (cfg := cfg) load produce a
  rw [name] at left
  exact left.compares (inspected load' check_ b) same

end ViveProofs.Effects.Api.Edits
