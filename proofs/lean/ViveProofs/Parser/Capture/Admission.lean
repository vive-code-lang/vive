-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Capture.Graph
import ViveProofs.Parser.Declarations.Admission
import ViveProofs.Parser.Modules.Graph

/-! From captured files to a declaration derivation. Each unit has
    the source text supplied at its physical path. An admitted unit
    without a place companion has a value AST and an S0 derivation. -/
namespace ViveProofs.Parser.Capture
open Vive.Surface (UnitSource ModuleGraph Frontend)
open Vive.Surface.ModuleGraph (restore)
open Declarations (GraphValue ProgramRules admit_graph_value)

def ParsedSource (graph : ModuleGraph) (u : UnitSource) :=
  Modules.Document u.label u.source u.path u.parsed graph.frames[u.parsed.name.text]?

theorem Provenance.document (files : Provenance c docs graph) (mem : u ∈ graph.modules) : ParsedSource graph u :=
  Modules.readGraphUnit_iff.mp (files.origin _ mem).2.2

theorem restore_document (loaded : restore c docs = .ok graph) (mem : u ∈ graph.modules) :
    docs[u.path]? = some u.source ∧ ParsedSource graph u := by
  have files := restore_provenance loaded
  exact ⟨(files.origin _ mem).2.1,files.document mem⟩

def ValueSource (g : Grammar.Rules) (u : UnitSource) :=
  GraphValue u.label u.source u.parsed ∧ Grammar.Lexer.Syntax g "program" u.label u.source .value

def AllValues (g : Grammar.Rules) (graph : ModuleGraph) := ∀ u ∈ graph.modules, ValueSource g u

theorem Provenance.value (files : Provenance c docs graph) (admit : Frontend.admit graph catalog options = .ok front)
    (mem : u ∈ graph.modules) (ordinary : graph.frames[u.parsed.name.text]? = none) (rules : ProgramRules g) :
    ValueSource g u := by
  have read := (files.origin _ mem).2.2
  rw [ordinary] at read
  exact admit_graph_value admit mem read rules

theorem restore_value (load : restore c docs = .ok graph) (admit : Frontend.admit graph catalog options = .ok front)
    (mem : u ∈ graph.modules) (ordinary : graph.frames[u.parsed.name.text]? = none) (rules : ProgramRules g) :
    docs[u.path]? = some u.source ∧ ValueSource g u := by
  have files := restore_provenance load
  exact ⟨(files.origin _ mem).2.1,files.value admit mem ordinary rules⟩

theorem Provenance.allValues (files : Provenance c docs graph) (admit : Frontend.admit graph catalog options = .ok front)
    (empty : graph.frames.isEmpty) (rules : ProgramRules g) : AllValues g graph := by
  intro u member
  apply files.value admit member _ rules
  have none_ := Std.HashMap.isEmpty_iff_forall_contains.mp empty u.parsed.name.text
  rw [Std.HashMap.contains_eq_isSome_getElem?] at none_
  simpa using none_

end ViveProofs.Parser.Capture
