-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered
import Vive.Core.Native.ScalarC.Group

/-! Link a typed optimized graph to every function reached by a
    scalar C call. All definitions come from the supplied unit. -/
namespace Vive.Compiler.Rendered.Groups
open Core

abbrev Chain (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit) :=
  Rendered.Chain source optimized root symbol unit (fun p notes => Native.ScalarC.Group.Image p root symbol unit notes)

def compose (source optimized : Checked) (root symbol : String) (unit : C.TranslationUnit) :
    Result (Chain source optimized root symbol unit) :=
  composeWith source optimized root symbol unit (fun p notes => Native.ScalarC.Group.inspectUnit p root symbol unit notes)

structure Issued (source : Checked) (l : Native.Lowering) (root : String) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  chain : Chain source l.graph root (l.toModule.symbol root) unit

def verify (source : Checked) (l : Native.Lowering) (root : String) : Result (Issued source l root) := do
  match h : l.render with
  | .error why => throw why
  | .ok unit => return ⟨unit,h,← compose source l.graph root (l.toModule.symbol root) unit⟩

end Vive.Compiler.Rendered.Groups
