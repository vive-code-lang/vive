-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Lowering

namespace Vive.Compiler.Rendered
open Core

/-- Capture one rendering to share its text between validators. -/
structure Emitted (l : Native.Lowering) where
  unit : C.TranslationUnit
  issued : l.render = .ok unit

def Emitted.read (l : Native.Lowering) : Result (Emitted l) :=
  match h : l.render with
  | .error why => .error why
  | .ok u => .ok ⟨u,h⟩

end Vive.Compiler.Rendered
