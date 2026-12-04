-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Signatures
import ViveProofs.Effects.Link.Bodies
import ViveProofs.Effects.Api.Frontend
import ViveProofs.Effects.Api.Edits.Bound
import ViveProofs.Effects.Api.Edits.Changes.Query
import ViveProofs.Effects.Api.Edits.Fragment
import ViveProofs.Effects.Api.Edits.Outline.Query
import ViveProofs.Effects.Api.Edits.Query
import ViveProofs.Effects.Package
import ViveProofs.Effects.Package.Allocation.Exits.Origin
import ViveProofs.Parser.Declarations.EffectDiagnostics
import ViveProofs.Surface.Layout.Order.Declarations
import ViveProofs.Surface.Layout.Order.Refusal
import ViveProofs.Surface.Layout.Representation.Frontend
import ViveProofs.Surface.Layout.Positions.Projection
import ViveProofs.Surface.Layout.Contracts.Selection

/-! S-EFFECT-001, the production transitive spawn-authority check for
    resolved Surface value functions and its module-admission path. -/
