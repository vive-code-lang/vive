-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Implementation
import ViveProofs.Effects.Package.Names
import ViveProofs.Effects.Package.Scope
import ViveProofs.Packages.Loader.Private

/-! S-MODULE-023 and VC-012. Manifest keys select exact declarations.
    Each implementation consumes one pending header. Its frame preserves
    the declared permissions and carries one renaming through both exits. -/
