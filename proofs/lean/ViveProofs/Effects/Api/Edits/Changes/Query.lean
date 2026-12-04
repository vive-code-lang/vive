-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Changes.Actions

/-! Replacing any ordinary statement bodies preserves the
    named public API, including its fingerprint, whenever
    both source graphs are accepted. The premise compares
    only the public flags, named declarations, import bindings
    and written signatures in the parsed source. -/
namespace ViveProofs.Effects.Api.Edits.Changes
open Vive.Surface
open Link
open ViveProofs.Surface.Rewrite (Paired)

theorem named_query {p q : Program} (load : ModuleGraph.restore cap docs = .ok graph)
    (left : Frontend.admit graph none opts = .ok p.toFrontend) (source : p.operations = none)
    (load' : ModuleGraph.restore cap' docs' = .ok graph') (right : Frontend.admit graph' none opts' = .ok q.toFrontend)
    (source' : q.operations = none) (edit : Edit graph graph') (pub : Routes.Exported graph n) :
    Preserved (Driver.interface p cfg) (Driver.interface q cfg) (some n) :=
  Routes.preserved load left source load' right source' edit.root edit.types pub (edit.exported pub) (edit.routes n)

end ViveProofs.Effects.Api.Edits.Changes
