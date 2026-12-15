-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Workers
import Vive.C.Floating.Header
import Vive.Compiler.Rendered.Emitted
import Vive.Core.Native.Prepare

/-!
# Inspecting complete floating workers in the issued C translation unit

`inspect` reads the issued C unit, locates and parses the
selected worker definition, and checks its success chain and each
possible refusal against the original Core procedure. It retains
the full unit, the definition's membership and symbol, and the
source and target paths over the same list of operations.
-/

namespace Vive.Core.Native.FloatingC

structure Image (p : Checked) (name symbol : String) (unit : C.TranslationUnit) where
  proc : CheckedProc
  selected : p.findProc? name = some proc
  source : Reference.FloatingSequence.Worker p.records proc
  definition : Workers.Definition unit symbol
  signature : Workers.Signature proc definition.worker
  chain : Workers.Chain definition.worker definition.worker.entry source.actions

structure Issued (p : Checked) (l : Lowering) (name : String) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  image : Image p name (l.toModule.symbol name) unit

/-- Bind a certified source path to the definition in the issued translation unit. -/
def inspectSource {p : Checked} {l : Lowering} (selected : p.findProc? name = some proc)
    (source : Reference.FloatingSequence.Worker p.records proc)
    (product : Compiler.Rendered.Emitted l) : Result (Issued p l name) := do
  let some d := Workers.locate? product.unit (l.toModule.symbol name)
    | throw s!"'{name}' has no complete C definition in the floating worker grammar"
  if sig : Workers.Signature proc d.worker then
    let some same := Workers.read d.worker d.worker.entry source.actions
      | throw s!"'{name}': C operations or exits differ from the selected floating sequence"
    return ⟨product.unit, product.issued, proc, selected, source, d, sig, same.down⟩
  else throw s!"'{name}': C physical carriers differ from the selected arguments or locals"

def inspect (p : Checked) (l : Lowering) (name : String) (product := Compiler.Rendered.Emitted.read l) :
    Result (Issued p l name) := do
  let rendered ← product
  let some ⟨proc, selected⟩ := (p.findProc? name).attach | throw s!"missing worker '{name}'"
  let some source := Reference.FloatingSequence.certify p.records proc
    | throw s!"'{name}' requires a straight-line sequence of IEEE operations and returns"
  inspectSource selected source rendered

/-- Numerical primitives read from the emitted function body. -/
def Issued.primitives (cert : Issued p l name) := C.Floating.Worker.primitives cert.image.definition.worker

abbrev Link (cert : Issued p l name) :=
  C.Floating.Header.Binding cert.unit cert.image.definition.text cert.image.definition.worker

def Issued.withHeader? (cert : Issued p l name) (header : C.Floating.Header.Certificate profile text) :
    Option (Link cert profile text) :=
  C.Floating.Header.bind? _ _ _ header

end Vive.Core.Native.FloatingC
