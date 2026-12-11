-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered

/-! Bind the checked scalar call graph to the C text issued by a lowering. -/
namespace Vive.Compiler.Rendered.Groups
open Core

structure Issued (source : Checked) (l : Native.Lowering) (root : String) (mode : Mode := .single) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  chain : Chain source l.graph root (l.toModule.symbol root) unit mode

def verify (source : Checked) (l : Native.Lowering) (root : String) (mode : Mode := .single)
    (product := Emitted.read l) :
    Result (Issued source l root mode) := do
  let ⟨u,h⟩ ← product
  return ⟨u,h,← compose source l.graph root (l.toModule.symbol root) u mode (Optimization.choices l)⟩

end Vive.Compiler.Rendered.Groups
