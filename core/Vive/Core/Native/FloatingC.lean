-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Workers
import Vive.C.Floating.Header
import Vive.Core.Native.Lowering
import Vive.Core.Native.Prepare

/-!
# Inspecting complete floating workers in the issued C translation unit

`inspect` renders the prepared lowering, locates and parses the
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

def inspectUnit (p : Checked) (name symbol : String) (unit : C.TranslationUnit) :
    Result (Image p name symbol unit) := do
  match selected : p.findProc? name with
  | none => throw s!"missing worker '{name}'"
  | some proc =>
    let some source := Reference.FloatingSequence.certify p.records proc
      | throw s!"'{name}' requires a straight-line sequence of IEEE operations and returns"
    let some d := Workers.locate? unit symbol
      | throw s!"'{name}' has no complete C definition in the floating worker grammar"
    if sig : Workers.Signature proc d.worker then
      let some same := Workers.read d.worker d.worker.entry source.actions
        | throw s!"'{name}': C operations or exits differ from the selected floating sequence"
      return ⟨proc, selected, source, d, sig, same.down⟩
    else throw s!"'{name}': C physical carriers differ from the selected arguments or locals"

structure Issued (p : Checked) (l : Lowering) (name : String) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  image : Image p name (l.toModule.symbol name) unit

def inspect (p : Checked) (l : Lowering) (name : String) : Result (Issued p l name) :=
  match rendered : l.render with
  | .error why => .error why
  | .ok u => (inspectUnit p name (l.toModule.symbol name) u).map fun image => ⟨u, rendered, image⟩

/-- Numerical primitives read from the emitted function body. -/
def Issued.primitives (cert : Issued p l name) := C.Floating.Worker.primitives cert.image.definition.worker

open C.Floating.Header (Profile Scoped)

/-- A definition using arithmetic helpers lies in the strict scope
    following the IEEE include. A bit-only definition is independent
    of the helper library. -/
abbrev Issued.Placed (cert : Issued p l name) :=
  cert.primitives = [] ∨ Scoped cert.unit cert.image.definition.text

structure Link (cert : Issued p l name) (profile : Profile) (text : String) where
  header : C.Floating.Header.Certificate profile text
  placed : cert.Placed

def Issued.withHeader? (cert : Issued p l name) (header : C.Floating.Header.Certificate profile text) : Option (Link cert profile text) :=
  if raw : cert.primitives.isEmpty then some ⟨header, .inl (by simpa using raw)⟩
  else if inside : Scoped cert.unit cert.image.definition.text then some ⟨header, .inr inside⟩ else none

end Vive.Core.Native.FloatingC
