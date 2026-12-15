-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Chain
import Vive.Compiler.Rendered.Emitted
import Vive.Compiler.Optimization.Lowering
import Vive.Core.Native.ScalarC

/-! Bind the checked scalar worker to the C text issued by a lowering. -/
namespace Vive.Compiler.Rendered
open Core

structure Issued (source : Checked) (l : Native.Lowering) (root : String) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  chain : Chain source l.graph root (l.toModule.symbol root) unit

inductive Certificate (source : Checked) (l : Native.Lowering) (root : String) where
  | direct (same : Native.ScalarC.Verified source l root)
  | optimized (checked : Issued source l root)

/-- Prefer the direct proof, which also preserves instruction fuel.
    Use optimizer correspondence for a changed sequence of blocks. -/
def verify (source : Checked) (l : Native.Lowering) (root : String) (product := Emitted.read l)
    (types := Typing.certify source root) :
    Result (Certificate source l root) := do
  let ⟨u,h⟩ ← product
  let symbol := l.toModule.symbol root
  if let .ok image := Native.ScalarC.inspectUnit source root symbol u then
    if let .ok typed := types then return .direct ((Native.ScalarC.Issued.mk u h image).withTyping typed)
  return .optimized ⟨u,h,← compose source l.graph root symbol u (Optimization.choices l)⟩

end Vive.Compiler.Rendered
