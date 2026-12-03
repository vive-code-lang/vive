-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.Request
import ViveProofs.Effects.Link.Roots
import ViveProofs.Effects.Api.Lookup
import ViveProofs.Effects.Api.Report

/-! S-EFFECT-001 at the ordinary source and public query boundaries.
    A restored root declaration selects its checked function in both
    the bulk and individual API. The reported token array comes from
    this declaration or from the terminal of a forwarding chain. -/
namespace ViveProofs.Effects.Api
open Vive.Surface
open Link (restored_root restored_distinct restored_separate restored_graph_names)

structure PublicFunction (g : ModuleGraph) (u : UnitSource) (d : Decl) (fn : FunctionDecl) : Prop where
  unit : u ∈ g.modules
  root : u.parsed.name.text = g.root
  member : d ∈ u.parsed.declarations
  visible : d.isPublic
  value : d.value = .function fn
  concrete : fn.typeParameters.isEmpty

theorem public_selected {p : Program} (load : ModuleGraph.restore c docs = .ok graph)
    (ok : Frontend.admit graph provider opts = .ok p.toFrontend) (ordinary : p.operations = none)
    (source : PublicFunction graph u d src) (req : Requested request d.name.text) (cfg : Program.LoadOptions) :
    ∃ row fn, Link.Published graph provider opts u d src p.checked row fn ∧
      Selected (Driver.interface p cfg) request d.name.text row := by
  obtain ⟨row,fn,pub,_⟩ := (restored_graph_names load).effects ok ordinary source.unit source.member source.value source.concrete
  have name := (restored_root load ok pub source.root source.visible).2
  exact ⟨row,fn,pub,selects (i := Driver.interface p cfg) (restored_distinct load ok) (restored_separate load ok)
    pub.member name req⟩

def Inherited (g : ModuleGraph) (provider : Option Provider.Catalog) (opts : Frontend.Options)
    (name : String) (bound : Option (Array Token)) :=
  ∃ units pre leaf, Expanded g provider opts units ∧ Link.Collect {g with modules := units} pre ∧
    Forward.Below pre.all leaf name ∧ Link.Annotation g leaf bound

theorem public_field {p : Program} (load : ModuleGraph.restore c docs = .ok graph)
    (ok : Frontend.admit graph provider opts = .ok p.toFrontend) (ordinary : p.operations = none)
    (source : PublicFunction graph u d src) (req : Requested request d.name.text)
    (run : (Driver.interface p cfg).api request = .ok result) :
    ∃ payload bound, (Driver.interface p cfg).contract request = .ok payload ∧ Field payload result d.name.text bound ∧
      (Forward.Terminal src → bound = src.effects) ∧
      (Symbols.forwarding src → Inherited graph provider opts (Link.key graph u d) bound) := by
  obtain ⟨row,fn,pub,selected⟩ := public_selected load ok ordinary source req cfg
  obtain ⟨doc,contract,field⟩ := effect_field run selected
  simp only [Vive.Surface.Effects.annotation,pub.value] at field
  refine ⟨doc,fn.effects,contract,field,pub.direct,?_⟩
  intro forward_
  obtain ⟨units,pre,leaf,_,expand,collect,path,_,_,copy,terminal⟩ := (pub.alias forward_).terminal
  rw [copy.2]
  exact ⟨units,pre,leaf,expand,collect,path,terminal⟩

/-- For a direct public procedure, inspect its authored annotation
    in the returned API and in the payload used by its fingerprint. -/
theorem authored_field {p : Program} (load : ModuleGraph.restore c docs = .ok graph)
    (ok : Frontend.admit graph provider opts = .ok p.toFrontend) (ordinary : p.operations = none)
    (source : PublicFunction graph u d src) (direct : Forward.Terminal src) (req : Requested request d.name.text)
    (run : (Driver.interface p cfg).api request = .ok result) :
    ∃ payload, (Driver.interface p cfg).contract request = .ok payload ∧ Field payload result d.name.text src.effects := by
  obtain ⟨payload,_,read,field,eq,_⟩ := public_field load ok ordinary source req run
  exact ⟨payload,read,eq direct ▸ field⟩

end ViveProofs.Effects.Api
