-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Flow.Image
import Vive.Core.Native.Lowering

/-! Inspect the mixed worker selected by the production lowering. -/

namespace Vive.Core.Native.FloatingC.Flow

abbrev Issued (p : Checked) (l : Lowering) (name : String) := Image p name (l.toModule.symbol name) l.render

def inspectDefinition (p : Checked) (l : Lowering) (name : String) (unit : C.TranslationUnit)
    (rendered : l.render = .ok unit) (d : Workers.Definition unit (l.toModule.symbol name)) :
    Result (Issued p l name) :=
  inspectImage p name _ unit rendered d

def inspect (p : Checked) (l : Lowering) (name : String) : Result (Issued p l name) :=
  match rendered : l.render with
  | .error why => .error why
  | .ok unit => do
    let some d := Workers.locate? unit (l.toModule.symbol name)
      | throw s!"'{name}' has no complete C definition in the mixed worker grammar"
    inspectDefinition p l name unit rendered d

end Vive.Core.Native.FloatingC.Flow
