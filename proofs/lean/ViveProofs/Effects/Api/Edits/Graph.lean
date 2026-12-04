-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Terminal
import ViveProofs.Effects.Api.Edits.Inputs
import ViveProofs.Effects.Api.Edits.Projections

/-! The named API of a public direct procedure is determined
    by the original graph's type declarations and its written
    signature. Both are interpreted in their lexical namespaces.
    The source condition also covers imported modules. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

theorem Unprojected.linked (load : ModuleGraph.restore c docs = .ok g) (h : Unprojected g)
    (ok : Frontend.admit g none opts = .ok front) (ordinary : front.operations = none) :
    ∃ l, Input g opts l ∧ linkGraph g false = .ok l ∧ Link.Identifiers g := by
  obtain ⟨us,l,expanded,run,_⟩ := prepared_units ok ordinary
  have ids := Link.expanded_identifiers load expanded
  refine ⟨l,⟨us,expanded,run⟩,?_⟩
  rw [h.identity expanded] at run ids
  exact ⟨run,ids⟩

theorem graph_query {p q : Program} (load : ModuleGraph.restore cap docs = .ok graph)
    (left : Frontend.admit graph none opts = .ok p.toFrontend) (source : p.operations = none)
    (load' : ModuleGraph.restore cap' docs' = .ok graph') (right : Frontend.admit graph' none opts' = .ok q.toFrontend)
    (source' : q.operations = none)
    (root : graph.root = graph'.root) (values : Link.Directory.catalogue graph = Link.Directory.catalogue graph')
    (signature : TerminalEntry graph n s) (signature' : TerminalEntry graph' n s) :
    Preserved (Driver.interface p cfg) (Driver.interface q cfg) (some n) := by
  obtain ⟨x,first,a,ids⟩ := (unprojected load left source).linked load left source
  obtain ⟨y,next,b,ids'⟩ := (unprojected load' right source').linked load' right source'
  apply input_query load left source load' right source' root first next
  exact ⟨(Link.Directory.linked ids a).trans (values.trans (Link.Directory.linked ids' b).symm),
    s,terminal_entry load a signature,terminal_entry load' b signature'⟩

end ViveProofs.Effects.Api.Edits
