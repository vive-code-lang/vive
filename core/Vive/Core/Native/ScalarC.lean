-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header.Selection
import Vive.Core.Native.Lowering
import Vive.Core.Native.Prepare
import Vive.Core.Typing
import Vive.Core.Native.ScalarC.Workers

/-! Read a complete worker definition from the ordinary native
    translation unit and validate it against the selected Core graph. -/

namespace Vive.Core.Native.ScalarC
open Vive.C.Scalar

structure Definition (texts : List String) (symbol : String) where
  text : String
  worker : Worker
  member : text ∈ texts
  parsed : Parser.parseWorker text = some worker
  named : worker.name = symbol

private def locate (symbol : String) : (texts : List String) → Option (Definition texts symbol)
  | [] => none
  | text :: texts => do
    match parsed : Parser.parseWorker text with
    | some w =>
      if same : w.name = symbol then return ⟨text,w,.head _,parsed,same⟩
    | none => pure ()
    let d ← locate symbol texts
    return ⟨d.text,d.worker,.tail _ d.member,d.parsed,d.named⟩

structure Image (p : Checked) (name symbol : String) (u : C.TranslationUnit) where
  proc : CheckedProc
  selected : p.findProc? name = some proc
  definition : Definition u.definitions symbol
  certificate : Workers.Certificate proc definition.worker

def inspectUnit (p : Checked) (name symbol : String) (u : C.TranslationUnit) : Result (Image p name symbol u) := do
  match selected : p.findProc? name with
  | none => throw s!"missing worker '{name}'"
  | some q =>
    let some d := locate symbol u.definitions
      | throw s!"'{name}' has no complete definition in the scalar C grammar"
    return ⟨q,selected,d,← Workers.certify q d.worker⟩

structure Issued (p : Checked) (l : Lowering) (name : String) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  image : Image p name (l.toModule.symbol name) unit

def inspect (p : Checked) (l : Lowering) (name : String) : Result (Issued p l name) :=
  match rendered : l.render with
  | .error why => .error why
  | .ok u => (inspectUnit p name (l.toModule.symbol name) u).map fun image => ⟨u,rendered,image⟩

structure Verified (p : Checked) (l : Lowering) (name : String) extends Issued p l name where
  notes : Typing.Notes
  typed : Typing.WellTyped p name notes

def Issued.verify (checked : Issued p l name) : Result (Verified p l name) := do
  let typed ← (Typing.certify p name).mapError (·.reason)
  return ⟨checked,typed.val,typed.property⟩

def verify (p : Checked) (l : Lowering) (name : String) : Result (Verified p l name) := do
  (← inspect p l name).verify

end Vive.Core.Native.ScalarC
