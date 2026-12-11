-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Input
import ViveProofs.Parser.Capture.Replay

/-! Capture a Surface module and its lexical import closure. The origin
    determines whether an explicitly supplied Core provider participates
    in admission and which source catalog the selected proof retains. -/
namespace ViveProofs.Supplied
open Vive.Core Vive.Compiler.Coverage Vive.Compiler.Correspondence

inductive Origin where | provider | surface

def Origin.Library : Origin → Type | .provider => Vive.Source.Files | .surface => Unit

structure Snapshot (o : Origin := .provider) where
  library : o.Library
  client : Vive.Surface.ModuleCapture
  documents : Std.HashMap String String

namespace Snapshot

private def capture (o : Origin) (library : o.Library) (graph : Vive.Surface.ModuleGraph) : Snapshot o :=
  ⟨library,graph.capture,Parser.Capture.documents graph⟩

def ofGraph (library : Vive.Source.Files) (graph : Vive.Surface.ModuleGraph) : Snapshot := capture .provider library graph
def ofSurface (graph : Vive.Surface.ModuleGraph) : Snapshot .surface := capture .surface () graph

def load (client library : System.FilePath) (overlay : Std.HashMap String String := {}) : IO Snapshot := do
  let provider ← Vive.Source.load library
  return ofGraph provider (← Vive.Surface.ModuleGraph.load client (files := overlay))

def loadSurface (client : System.FilePath) (overlay : Std.HashMap String String := {}) : IO (Snapshot .surface) := do
  return ofSurface (← Vive.Surface.ModuleGraph.load client (files := overlay))

/-- Re-admit the captured lexical closure as one physical root, using
    the import resolver of the ordinary source replay. -/
def restore (s : Snapshot .surface) : Result Vive.Source.Files := do
  let reader := Vive.Surface.ModuleGraph.Traversal.captured s.client s.documents
  let site := Vive.Surface.Site.atPosition 1 1
  let entry := s.client.entry
  let path ← reader.resolve entry site entry
  let text ← reader.read entry site entry path
  let files : Vive.Source.Files := {texts := [(path,text.text)],lexicalTexts := s.documents}
  files.restore #[(path,s.client)]

def compile : {o : Origin} → Snapshot o → Result FileInput
  | .provider,s => do
    let provider ← ProviderSource.admit s.library
    provider.bind (← Vive.Surface.ModuleGraph.restore s.client s.documents)
  | .surface,s => do
    let files ← s.restore
    return ⟨← Vive.Compiler.fromFiles files,files.texts.head!.1,.standalone (some files)⟩

theorem standalone {s : Snapshot .surface} (h : s.compile = .ok input) :
    ∃ files, s.restore = .ok files ∧ Vive.Compiler.fromFiles files = .ok input.program ∧
      input.root = files.texts.head!.1 ∧ input.evidence = .standalone (some files) := by
  rw [compile] at h
  obtain ⟨f,source,h⟩ := Result.bind_ok h
  obtain ⟨p,program,h⟩ := Result.bind_ok h
  cases h; exact ⟨f,source,program,rfl,rfl⟩

end Snapshot

def Origin.retains (o : Origin) (i : FileInput) (c : Catalog) : Prop := match o with
  | .provider => i.evidence = .client c
  | .surface => ∃ files, i.evidence = .standalone (some files) ∧ c = fileCatalog files i.program

end ViveProofs.Supplied
