-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Lowering
import Vive.Core.Native.ScalarC.Image
import Vive.Core.Typing

/-! Bind the validated C worker to the production lowering and the
    typing of its selected graph. -/

namespace Vive.Core.Native.ScalarC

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
