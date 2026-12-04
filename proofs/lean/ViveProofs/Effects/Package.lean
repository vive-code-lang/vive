-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Allocation.Positions
import ViveProofs.Effects.Package.Allocation.Primary
import ViveProofs.Effects.Package.Allocation.Outputs
import ViveProofs.Effects.Package.Manifest
import ViveProofs.Effects.Package.Manifest.Workers
import ViveProofs.Effects.Package.Claims
import ViveProofs.Effects.Package.Qualifiers
import ViveProofs.Effects.Package.Headers
import ViveProofs.Effects.Package.Prototypes
import ViveProofs.Effects.Package.Consumer.Forward
import ViveProofs.Effects.Package.Consumer.Masks

/-! S-MODULE-023 and S-EFFECT-001 at the Surface package boundary.
    The logical export resolver follows finite visible import paths,
    requalifying types and inheriting the terminal effect tokens. -/
