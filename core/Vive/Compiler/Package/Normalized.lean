-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Image
import Vive.Compiler.Package.Normalized.Declarations
import Vive.Compiler.Correspondence.SourceEquality

/-! The archive stores instruction words. Compare repeated declarations
    in that representation while retaining every other checked field. -/
namespace Vive.Compiler.Package

instance : DecidableEq FrameMasks := inferInstanceAs (DecidableEq (Array Nat))
deriving instance DecidableEq for Core.ResidentCall, Core.SliceInterface, Body

def Normalized.body (b : Body) : Body := {b with decl := Normalized.procedure b.decl}

end Vive.Compiler.Package
