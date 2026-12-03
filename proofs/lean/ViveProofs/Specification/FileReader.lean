-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Specification

/-! Share the loaded graph and the source catalog across entry queries.
The equality in `Reader` checks the full result of the original reader,
including its certificates and errors. -/
namespace ViveProofs.Specification.FileReader
open Vive.Core Vive.Compiler Vive.Compiler.Correspondence
open ViveProofs

private abbrev Configure := Program → Result Program

private abbrev Loaded (files : Vive.Source.Files) (f : Configure) := Result {p : Checked // fromFiles files f = .ok p}

private def retain (step : Result α) : Result {v : α // step = .ok v} :=
  match step with
  | .error why => .error why
  | .ok p => .ok ⟨p,rfl⟩

abbrev FileCertificate (files : Vive.Source.Files) (f : Configure) (root : String) :=
  Verified fun t : Surface.Translation files root f => Certificate t.selected

/-- Expose the common prefix of `Specification.certify` as an argument. -/
private def withInput (files : Vive.Source.Files) (input : Loaded files f) (root : String) :
    Result (FileCertificate files f root) := do
  let t ← show Result (Surface.Translation files root f) from do
    let ⟨p,h⟩ ← input
    return ⟨p,h, ← Surface.select p (Selection.standalone p) (fileCatalog files p) root⟩
  return ⟨t, ← check t.selected⟩

structure Reader (direct : (name : String) → Result (FileCertificate files f name)) where
  get : (name : String) → Result (FileCertificate files f name)
  same : ∀ name, get name = direct name

private def share (files : Vive.Source.Files) (input : Loaded files f) : Reader (withInput files input) :=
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

private theorem retained {r : Result α} (h : r = .ok p) : retain r = .ok ⟨p,h⟩ := by
  cases h; rfl

def admitted (files : Vive.Source.Files) (f : Configure) (p : Checked) (ok : fromFiles files f = .ok p) :
    Reader (fun root => Specification.certify files root f) :=
  let prepared := share files (.ok ⟨p,ok⟩)
  ⟨prepared.get, by
    intro n
    rw [prepared.same]
    change _ = withInput files (retain (fromFiles files f)) n
    rw [retained ok]⟩

def reader (files : Vive.Source.Files) (f : Configure) : Reader (fun root => Specification.certify files root f) :=
  share files (retain (fromFiles files f))
end ViveProofs.Specification.FileReader
