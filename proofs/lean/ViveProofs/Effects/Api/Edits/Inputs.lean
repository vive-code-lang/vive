-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Sources

/-! The agreement required by the query theorem is checked
    on the linked source before type inference starts. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

def Input (g : ModuleGraph) (o : Frontend.Options) (l : Linked) :=
  ∃ us, Expanded g none o us ∧ linkGraph {g with modules := us} false = .ok l

theorem linked_input (ok : Frontend.admit g none opts = .ok p) (ordinary : p.operations = none) (receipt : Input g opts l) :
    p.linked.units = l.units ∧ p.linked.publicNames = l.publicNames := by
  obtain ⟨_,_,x,join,names,_,units,_⟩ := invoked_link ok ordinary
  obtain ⟨_,exp,run⟩ := receipt
  cases Except.ok.inj (x.symm.trans exp)
  cases Except.ok.inj (join.symm.trans run)
  exact ⟨units,names⟩

theorem agreed (ok : Frontend.admit g none opts = .ok p) (ordinary : p.operations = none) (receipt : Input g opts l)
    (ok' : Frontend.admit g' none opts' = .ok q) (ordinary' : q.operations = none) (receipt' : Input g' opts' m)
    (base : Agreement l m n) : Agreement p.linked q.linked n := by
  obtain ⟨us,names⟩ := linked_input ok ordinary receipt
  obtain ⟨vs,labels⟩ := linked_input ok' ordinary' receipt'
  constructor
  · rw [us,vs]
    exact base.shapes
  · unfold Exposes
    rw [us,vs,names,labels]
    exact base.public_

theorem input_query {p q : Program} (load : ModuleGraph.restore cap docs = .ok graph)
    (produce : Frontend.admit graph none opts = .ok p.toFrontend) (a : p.operations = none)
    (load' : ModuleGraph.restore cap' docs' = .ok graph') (build : Frontend.admit graph' none opts' = .ok q.toFrontend)
    (b : q.operations = none) (name : graph.root = graph'.root)
    (inputs : Input graph opts l) (inputs' : Input graph' opts' m) (headers : Agreement l m n) :
    Preserved (Driver.interface p cfg) (Driver.interface q cfg) (some n) :=
  restored load produce a load' build b name (agreed produce a inputs build b inputs' headers)

end ViveProofs.Effects.Api.Edits
