-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Definitions
import Vive.C.Scalar.Header.WordHelper
import Vive.C.TranslationUnit
import Vive.Core.Native.ScalarC.Workers

/-! Validate a complete scalar worker definition in a supplied translation
    unit against the selected Core procedure and its helper declarations. -/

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
  resolved : Worker.resolve u.definitions symbol = some definition.worker

def Image.withRules (img : Image p name symbol u rules) {other : CheckedProc → Worker → Type}
    (e : other img.proc img.definition.worker) : Image p name symbol u other :=
  ⟨img.proc,img.selected,img.definition,e,img.helpers,img.resolved⟩

def inspectWith {rules : CheckedProc → Worker → Type} (certify : ∀ q w, Result (rules q w))
    (p : Checked) (name symbol : String) (u : C.TranslationUnit) : Result (Image p name symbol u rules) := do
  match selected : p.findProc? name with
  | none => throw s!"missing worker '{name}'"
  | some q =>
    match found : Worker.locate symbol u.definitions with
    | none => throw s!"'{name}' has no complete definition in the scalar C grammar"
    | some d =>
      if links : WordHelper.Linked u.declarations d.worker.helpers then
        return ⟨q,selected,d,← certify q d.worker,links,by rw [Worker.resolve,found]; rfl⟩
      throw s!"'{name}' requires a matching signed shift definition"

def inspectUnit (p : Checked) (name symbol : String) (u : C.TranslationUnit) : Result (Image p name symbol u) :=
  inspectWith Workers.certify p name symbol u

end Vive.Core.Native.ScalarC
