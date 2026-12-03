-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File
import ViveProofs.Surface.Frontend
import ViveProofs.Parser.Capture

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
  ⟨library, graph.capture, Parser.Capture.documents graph⟩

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

/-- Select among the roots of an already admitted client and its provider. -/
def fromInput (s : Snapshot) (input : FileInput) (compiled : s.compile = .ok input) : Result (Select s) := do
  match evidence : input.evidence with
  | .client catalog =>
    let select := Surface.select input.program (Selection.standalone input.program) catalog
    return fun root => do
      let t ← select root
      return ⟨input,compiled,catalog,evidence,t⟩
  | _ => throw "expected the supplied library's source catalog"

/-- Admit a snapshot once, then select any number of roots with the same
    input and retained catalog. -/
def prepare (s : Snapshot) : Result (Select s) := do
  match compiled : s.compile with
  | .error error => throw error
  | .ok input => fromInput s input compiled

theorem prepare_eq (ok : Snapshot.compile s = .ok input) : prepare s = fromInput s input ok := by
  unfold prepare
  split
  · rename_i reason eq
    cases eq.symm.trans ok
  · rename_i arg eq
    cases Except.ok.inj (eq.symm.trans ok)
    rfl

def certify (s : Snapshot) (root : String) : Result (Translation s root) := do
  (← prepare s) root

theorem prepared (h : prepare s = .ok select) : certify s root = select root := by
  rw [certify,h]
  rfl

private theorem binding (h : ProviderSource.bind provider graph = .ok input) :
    graph.frames.isEmpty ∧ ∃ front, Vive.Surface.Frontend.admit graph (some provider.catalog) = .ok front ∧
      input.root = graph.modules[0]!.path := by
  unfold ProviderSource.bind at h
  by_cases empty : graph.frames.isEmpty
  · simp only [empty,↓reduceIte,pure_bind] at h
    obtain ⟨front,admit,h⟩ := Result.bind_ok h
    refine ⟨empty,front,admit,?_⟩
    split at h
    all_goals
      repeat' obtain ⟨_,_,h⟩ := Result.bind_ok h
      cases h
      rfl
  · simp only [if_neg empty] at h
    cases h

/-- The lexical client documents of this compiler invocation. The
    provider is supplied through its own checked declaration catalog. -/
def ClientSources (s : Snapshot) (grammar : Grammar.Rules) (root : String) :=
  ∃ graph, Vive.Surface.ModuleGraph.restore s.client s.documents = .ok graph ∧
    Parser.Capture.Provenance s.client s.documents graph ∧ Parser.Capture.AllValues grammar graph ∧
    graph.modules[0]!.path = root

theorem Snapshot.sources (compiled : s.compile = .ok input) (rules : Parser.Declarations.ProgramRules g) :
    ClientSources s g input.root := by
  unfold Snapshot.compile at compiled
  obtain ⟨_,_,h⟩ := Result.bind_ok compiled
  obtain ⟨graph,read,ok⟩ := Result.bind_ok h
  obtain ⟨empty,_,admit,root⟩ := binding ok
  have files := Parser.Capture.restore_provenance read
  exact ⟨graph,read,files,files.allValues admit empty rules,root.symm⟩

theorem Translation.sources (t : Translation s root) (rules : Parser.Declarations.ProgramRules g) :
    ClientSources s g t.input.root := s.sources t.compiled rules

end ViveProofs.Supplied
