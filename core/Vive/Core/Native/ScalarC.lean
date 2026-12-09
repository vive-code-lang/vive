-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header.Counters
import Vive.C.Scalar.Header.Product
import Vive.C.Scalar.Header.WordHelper
import Vive.C.Scalar.Definitions
import Vive.Core.Native.Lowering
import Vive.Core.Native.Prepare
import Vive.Core.Typing
import Vive.Core.Native.ScalarC.Workers

/-! Read a complete worker definition from the ordinary native
    translation unit and validate it against the selected Core graph. -/

namespace Vive.Core.Native.ScalarC
open Vive.C.Scalar

abbrev Definition := Worker.Definition

structure Image (p : Checked) (name symbol : String) (u : C.TranslationUnit)
    (Rules : CheckedProc → Worker → Type := Workers.Certificate) where
  proc : CheckedProc
  selected : p.findProc? name = some proc
  definition : Definition u.definitions symbol
  certificate : Rules proc definition.worker
  helpers : WordHelper.Linked u.declarations definition.worker.helpers

def Image.withRules (img : Image p name symbol u rules) {other : CheckedProc → Worker → Type}
    (e : other img.proc img.definition.worker) : Image p name symbol u other :=
  ⟨img.proc,img.selected,img.definition,e,img.helpers⟩

def inspectWith {rules : CheckedProc → Worker → Type} (certify : ∀ q w, Result (rules q w))
    (p : Checked) (name symbol : String) (u : C.TranslationUnit) : Result (Image p name symbol u rules) := do
  match selected : p.findProc? name with
  | none => throw s!"missing worker '{name}'"
  | some q =>
    let some d := Worker.locate symbol u.definitions
      | throw s!"'{name}' has no complete definition in the scalar C grammar"
    if links : WordHelper.Linked u.declarations d.worker.helpers then
      return ⟨q,selected,d,← certify q d.worker,links⟩
    throw s!"'{name}' requires a matching signed shift definition"

def inspectUnit (p : Checked) (name symbol : String) (u : C.TranslationUnit) : Result (Image p name symbol u) :=
  inspectWith Workers.certify p name symbol u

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

def Issued.verify (checked : Issued p l name) (types : Typing.Entries p := Typing.typedEntry p) : Result (Verified p l name) := do
  let typed ← types name
  return ⟨checked,typed.val,typed.property⟩

def verify (p : Checked) (l : Lowering) (name : String) (types : Typing.Entries p := Typing.typedEntry p) :
    Result (Verified p l name) := do
  (← inspect p l name).verify types

end Vive.Core.Native.ScalarC
