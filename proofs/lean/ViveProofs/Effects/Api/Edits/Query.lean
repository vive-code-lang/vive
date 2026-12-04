-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Plain

/-! Identity of the full named API from original declarations.
    The two sources may differ in ordinary bodies, positions and
    procedures outside the requested signature. -/
namespace ViveProofs.Effects.Api.Edits
open Vive.Surface
open Driver (Interface)

theorem source_query {p q : Program} (load : ModuleGraph.restore cap docs = .ok graph)
    (left : Frontend.admit graph none opts = .ok p.toFrontend) (source : p.operations = none) (base : Plain graph)
    (load' : ModuleGraph.restore cap' docs' = .ok graph') (right : Frontend.admit graph' none opts' = .ok q.toFrontend)
    (source' : q.operations = none) (base' : Plain graph')
    (root : graph.root = graph'.root) (values : schemas graph = schemas graph')
    (signature : Authored graph n s) (signature' : Authored graph' n s) :
    Preserved (Driver.interface p cfg) (Driver.interface q cfg) (some n) := by
  have a := base.originals left source
  have b := base'.originals right source'
  apply restored load left source load' right source' root
  exact ⟨(inputs a).symm.trans (values.trans (inputs b)),s,authored load left source a signature,authored load' right source' b signature'⟩

end ViveProofs.Effects.Api.Edits
