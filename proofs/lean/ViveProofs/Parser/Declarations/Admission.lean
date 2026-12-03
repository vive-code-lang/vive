-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import ViveProofs.Parser.Declarations.Classification

/-! Both the entry and imported modules pass the private-operation
    rules before the frontend produces an admitted graph. Their original
    value declarations therefore have S0 derivations. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Frontend ModuleGraph UnitSource readGraphUnit parseModule)
open Vive.Surface.Operations (checkImport)
open Operations (Validated ok_bind)

private def checkedImport (unit : UnitSource) (_ : PUnit) : Except String (ForInStep PUnit) := do
  checkImport unit.label unit.parsed
  return .yield ()

private theorem imports_valid (h : forIn (xs : List UnitSource) () checkedImport = .ok r) :
    ∀ x ∈ xs, Validated x.label x.parsed := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨_,first,tail⟩ := ok_bind h
    unfold checkedImport at first
    obtain ⟨_,pass,sent⟩ := ok_bind first
    cases sent
    exact List.forall_mem_cons.mpr ⟨Operations.validated_import pass,ih tail⟩

theorem admit_validated (h : Frontend.admit graph catalog options = .ok front) (member : unit ∈ graph.modules) :
    Validated unit.label unit.parsed := by
  unfold Frontend.admit at h
  obtain ⟨_,_,more⟩ := ok_bind h
  obtain ⟨r,imports,more⟩ := ok_bind more
  obtain ⟨_,entry,_⟩ := ok_bind more
  change forIn (graph.modules.extract 1 graph.modules.size) () checkedImport = .ok r at imports
  rw [←Array.forIn_toList] at imports
  obtain ⟨i,live,eq⟩ := Array.getElem_of_mem member
  cases i with
  | zero =>
    rw [getElem!_pos graph.modules 0 live,eq] at entry
    exact Operations.validated entry
  | succ i =>
    apply imports_valid imports unit
    apply List.mem_iff_getElem?.mpr
    refine ⟨i,?_⟩
    have inside : i < graph.modules.size - 1 := by omega
    simp [inside,Nat.add_comm,live,eq]

theorem admit_syntax (h : Frontend.admit graph catalog options = .ok front) (member : unit ∈ graph.modules)
    (read : parseModule unit.label unit.source = .ok unit.parsed) (plain : WithoutFrames unit.parsed.declarations.toList)
    (rules : ProgramRules g) : Grammar.Lexer.Syntax g "program" unit.label unit.source (readerProfile unit.label unit.source) :=
  (parseModule_tree_iff.mp ⟨read,plain⟩).checked (admit_validated h member) rules

theorem admit_graph_value (h : Frontend.admit graph catalog options = .ok front) (member : unit ∈ graph.modules)
    (read : readGraphUnit unit.label unit.source unit.path = .ok (unit.parsed,none)) (rules : ProgramRules g) :
    GraphValue unit.label unit.source unit.parsed ∧ Grammar.Lexer.Syntax g "program" unit.label unit.source .value :=
  validated_graph read (admit_validated h member) rules

theorem admit_graph_syntax (h : Frontend.admit graph catalog options = .ok front) (member : unit ∈ graph.modules)
    (read : readGraphUnit unit.label unit.source unit.path = .ok (unit.parsed,none)) (rules : ProgramRules g) :
    Grammar.Lexer.Syntax g "program" unit.label unit.source .value :=
  (admit_graph_value h member read rules).2

end ViveProofs.Parser.Declarations
