-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Authored
import ViveProofs.Effects.Package.Implementation

/-! S-MODULE-023 and S-EFFECT-001 at the Surface package boundary.
    The logical export resolver follows finite visible import paths,
    requalifying types and inheriting the terminal effect tokens. -/
