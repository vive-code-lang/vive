-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization
import Vive.Core.Native.ScalarC

/-!
# Matching a source worker to optimized C text

The optimizer changes which private slots are definitely initialized.
Reconstruct the typing masks on its result, validate the source against
that graph, and check the complete rendered definition against the same
graph. The reconstructed graph is used only as a proof intermediate.
-/

namespace Vive.Compiler.Rendered
open Core

structure Chain (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit) where
  original : CheckedProc
  selected : source.findProc? root = some original
  target : Typing.Reconstruction optimized root (CallFrame.infer optimized)
  optimization : Optimization.Certificate source target.graph root
  image : Native.ScalarC.Image target.graph root symbol unit

def compose (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit) :
    Result (Chain source optimized root symbol unit) := do
  match h : source.findProc? root with
  | none => throw s!"missing source worker '{root}'"
  | some original =>
    let target ← (Typing.reconstruct optimized root (CallFrame.infer optimized)).mapError (·.reason)
    let image ← Native.ScalarC.inspectUnit target.graph root symbol unit
    let optimization ← (Optimization.validate source target.graph root).mapError (·.reason)
    return ⟨original,h,target,optimization,image⟩

structure Issued (source : Checked) (l : Native.Lowering) (root : String) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  chain : Chain source l.graph root (l.toModule.symbol root) unit

inductive Certificate (source : Checked) (l : Native.Lowering) (root : String) where
  | direct (same : Native.ScalarC.Verified source l root)
  | optimized (checked : Issued source l root)

/-- Prefer the direct proof, which also preserves instruction fuel.
    Use optimizer correspondence for a changed sequence of blocks. -/
def verify (source : Checked) (l : Native.Lowering) (root : String) :
    Result (Certificate source l root) := do
  match h : l.render with
  | .error why => throw why
  | .ok u =>
    let symbol := l.toModule.symbol root
    if let .ok image := Native.ScalarC.inspectUnit source root symbol u then
      if let .ok proof := (Native.ScalarC.Issued.mk u h image).verify then return .direct proof
    return .optimized ⟨u,h,← compose source l.graph root symbol u⟩

end Vive.Compiler.Rendered
