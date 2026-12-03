-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Supplied.Snapshot
import ViveProofs.Surface.Frontend

/-! Select individual roots from the same admission, retaining the
    source catalog tied to the standalone or provider-bound origin. -/
namespace ViveProofs.Supplied
open Vive.Core Vive.Compiler.Coverage Vive.Compiler.Correspondence

variable {o : Origin}

structure Translation (s : Snapshot o) (root : String) where
  input : FileInput
  compiled : s.compile = .ok input
  catalog : Catalog
  evidence : o.retains input catalog
  selected : Surface.Selected input.program (Selection.standalone input.program) catalog root

abbrev Select (s : Snapshot o) := (root : String) → Result (Translation s root)

private def selectFrom (s : Snapshot o) (input : FileInput) (compiled : s.compile = .ok input)
    (catalog : Catalog) (evidence : o.retains input catalog) : Select s :=
  let select := Surface.select input.program (Selection.standalone input.program) catalog
  fun root => do
    let t ← select root
    return ⟨input,compiled,catalog,evidence,t⟩

def fromInput {o} (s : Snapshot o) (input : FileInput) (compiled : s.compile = .ok input) : Result (Select s) := do
  match o,evidence : input.evidence with
  | .provider,.client catalog => return selectFrom s input compiled catalog evidence
  | .surface,.standalone (some files) => return selectFrom s input compiled (fileCatalog files input.program) ⟨files,evidence,rfl⟩
  | _,_ => throw "expected the captured source catalog"

/-- Admit a snapshot once, then select any number of roots with the same
    input and retained catalog. -/
def prepare (s : Snapshot o) : Result (Select s) := do
  match compiled : s.compile with
  | .error error => throw error
  | .ok input => fromInput s input compiled

theorem prepare_eq {s : Snapshot o} (ok : Snapshot.compile s = .ok input) : prepare s = fromInput s input ok := by
  unfold prepare
  split
  · rename_i reason eq
    cases eq.symm.trans ok
  · rename_i arg eq
    cases Except.ok.inj (eq.symm.trans ok)
    rfl

def certify (s : Snapshot o) (root : String) : Result (Translation s root) := do
  (← prepare s) root

theorem prepared {s : Snapshot o} {select : Select s} (h : prepare s = .ok select) : certify s root = select root := by
  rw [certify,h]
  rfl

private theorem binding (h : ProviderSource.bind provider graph = .ok input) :
    graph.frames.isEmpty ∧ ∃ front, Vive.Surface.Frontend.admit graph (some provider.catalog) = .ok front ∧
      input.root = graph.modules[0]!.path ∧ ∃ catalog, input.evidence = .client catalog := by
  unfold ProviderSource.bind at h
  by_cases empty : graph.frames.isEmpty
  · simp only [empty,↓reduceIte,pure_bind] at h
    obtain ⟨front,admit,h⟩ := Result.bind_ok h
    refine ⟨empty,front,admit,?_⟩
    split at h
    all_goals
      repeat' obtain ⟨_,_,h⟩ := Result.bind_ok h
      cases h
      exact ⟨rfl,_,rfl⟩
  · simp only [if_neg empty] at h
    cases h

theorem Snapshot.retained {s : Snapshot o} (compiled : s.compile = .ok input) : ∃ c, o.retains input c := by
  cases o
  · rw [Snapshot.compile] at compiled
    obtain ⟨_,_,h⟩ := Result.bind_ok compiled
    obtain ⟨_,_,ok⟩ := Result.bind_ok h
    obtain ⟨_,_,_,_,c,evidence⟩ := binding ok
    exact ⟨c,evidence⟩
  · obtain ⟨files,_,_,_,evidence⟩ := Snapshot.standalone compiled
    exact ⟨fileCatalog files input.program,files,evidence,rfl⟩

/-- The lexical client documents of this compiler invocation. The
    provider is supplied through its own checked declaration catalog. -/
def ClientSources (s : Snapshot) (grammar : Grammar.Rules) (root : String) :=
  ∃ graph, Vive.Surface.ModuleGraph.restore s.client s.documents = .ok graph ∧
    Parser.Capture.Provenance s.client s.documents graph ∧ Parser.Capture.AllValues grammar graph ∧
    graph.modules[0]!.path = root

theorem Snapshot.sources (compiled : s.compile = .ok input) (rules : Parser.Declarations.ProgramRules g) :
    ClientSources s g input.root := by
  rw [Snapshot.compile] at compiled
  obtain ⟨_,_,h⟩ := Result.bind_ok compiled
  obtain ⟨graph,read,ok⟩ := Result.bind_ok h
  obtain ⟨empty,_,admit,root,_⟩ := binding ok
  have files := Parser.Capture.restore_provenance read
  exact ⟨graph,read,files,files.allValues admit empty rules,root.symm⟩

theorem Translation.sources (t : Translation s root) (rules : Parser.Declarations.ProgramRules g) :
    ClientSources s g t.input.root := s.sources t.compiled rules

private theorem fromInput_retained (s : Snapshot o) (input : FileInput) (compiled : s.compile = .ok input)
    (catalog : Catalog) (keep : o.retains input catalog) :
    fromInput s input compiled = .ok (selectFrom s input compiled catalog keep) := by
  cases input with
  | mk program root evidence =>
    cases o with
    | provider =>
      change evidence = .client catalog at keep
      subst evidence
      rfl
    | surface =>
      obtain ⟨files,found,cat⟩ := keep
      change evidence = .standalone (some files) at found
      subst evidence
      subst catalog
      rfl

/-- Reproduce the entire translation from its retained catalog and selected
    graph, for a surface-only capture or one with an explicit provider. -/
theorem Translation.replay (t : Translation s root) : certify s root = .ok t := by
  cases t with
  | mk input compiled catalog evidence picked =>
    rw [certify,prepare_eq compiled,fromInput_retained s input compiled catalog evidence]
    simp only [selectFrom,bind,Except.bind,pure,Except.pure,picked.replay]

end ViveProofs.Supplied
