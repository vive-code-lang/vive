-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File
import ViveProofs.Surface.Frontend

/-! Capture a Surface import closure and its explicitly supplied Core
    library. Replaying the capture uses the same admission and binding
    functions as the coverage command. -/
namespace ViveProofs.Supplied
open Vive.Core Vive.Compiler.Coverage Vive.Compiler.Correspondence

structure Snapshot where
  library : Vive.Source.Files
  client : Vive.Surface.ModuleCapture
  documents : Std.HashMap String String

def Snapshot.ofGraph (library : Vive.Source.Files) (graph : Vive.Surface.ModuleGraph) : Snapshot :=
  ⟨library, graph.capture, .ofList (graph.modules.toList.map fun u => (u.path,u.source))⟩

def Snapshot.load (client library : System.FilePath) (overlay : Std.HashMap String String := {}) :
    IO Snapshot := do
  let provider ← Vive.Source.load library
  return .ofGraph provider (← Vive.Surface.ModuleGraph.load client (files := overlay))

/-- Replay module parsing, provider declarations, client admission, and
    lowering with the captured logical-to-physical import mapping. -/
def Snapshot.compile (s : Snapshot) : Result FileInput := do
  let provider ← ProviderSource.admit s.library
  provider.bind (← Vive.Surface.ModuleGraph.restore s.client s.documents)

structure Translation (s : Snapshot) (root : String) where
  input : FileInput
  compiled : s.compile = .ok input
  catalog : Catalog
  evidence : input.evidence = .client catalog
  selected : Surface.Selected input.program (Selection.standalone input.program) catalog root

abbrev Select (s : Snapshot) := (root : String) → Result (Translation s root)

/-- Admit a snapshot once, then select any number of roots with the same
    input and retained catalog. -/
def prepare (s : Snapshot) : Result (Select s) := do
  match compiled : s.compile with
  | .error error => throw error
  | .ok input =>
    match evidence : input.evidence with
    | .client catalog =>
      return fun root => do
        let t ← Surface.select input.program (Selection.standalone input.program) catalog root
        return ⟨input,compiled,catalog,evidence,t⟩
    | _ => throw "expected the supplied library's source catalog"

def certify (s : Snapshot) (root : String) : Result (Translation s root) := do
  (← prepare s) root

theorem prepared (h : prepare s = .ok select) : certify s root = select root := by
  rw [certify,h]
  rfl

end ViveProofs.Supplied
