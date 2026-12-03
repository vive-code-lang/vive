-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Specification

/-! Share the loaded graph and the source catalog across entry queries.
The equality in `Reader` checks the full result of the original reader,
including its certificates and errors. -/
namespace Census
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence
open ViveProofs
open Specification (Verified Certificate check)

private abbrev Loaded (files : Vive.Source.Files) := Result {p : Checked // fromFiles files = .ok p}

private def retain (step : Result α) : Result {v : α // step = .ok v} :=
  match step with
  | .error why => .error why
  | .ok p => .ok ⟨p,rfl⟩

abbrev FileCertificate (files : Vive.Source.Files) (root : String) :=
  Verified fun t : Surface.Translation files root => Certificate t.selected

/-- Expose the common prefix of `Specification.certify` as an argument. -/
private def withInput (files : Vive.Source.Files) (input : Loaded files) (root : String) :
    Result (FileCertificate files root) := do
  let t ← show Result (Surface.Translation files root) from do
    let ⟨p,h⟩ ← input
    return ⟨p,h, ← Surface.select p (Selection.standalone p) (fileCatalog files p) root⟩
  return ⟨t, ← check t.selected⟩

structure Reader (direct : (name : String) → Result (FileCertificate files name)) where
  get : (name : String) → Result (FileCertificate files name)
  same : ∀ name, get name = direct name

private def share (files : Vive.Source.Files) (input : Loaded files) : Reader (withInput files input) :=
  match input with
  | .error e => ⟨fun _ => .error e, by intros; rfl⟩
  | .ok ⟨p,loaded⟩ =>
    let select := Surface.select p (Selection.standalone p) (fileCatalog files p)
    ⟨fun root => do
        let selected ← select root
        return ⟨⟨p,loaded,selected⟩, ← check selected⟩,
      by
        intro root
        simp [select, withInput, bind, Except.bind]
        split <;> rfl⟩

def reader (files : Vive.Source.Files) : Reader (fun root => Specification.certify files root) :=
  share files (retain (fromFiles files))
end Census
