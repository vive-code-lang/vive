-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.Lexical.Graph
import Vive.Surface.ModuleGraph

/-! The lexical reader’s exact precedence for supplied text and disk-backed origins. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Lexical
open Vive.Analysis.IOOrder (Fallible)

open Vive.Surface ModuleGraph
open _root_.System (FilePath)

def basename (file : FilePath) := file.fileName.getD file.toString

/-- A document explicitly supplied for the entry takes priority. -/
def replacement (entry : FilePath) (source : Option String) (label : String) :=
  if label == basename entry then source else none

/-- The virtual name, full logical path, and canonical path, in priority order. -/
def available (entry : FilePath) (tab : Table) (label key : String) :=
  tab[label]? <|> tab[(entry.parent.getD "." / label).toString]? <|> tab[key]?

def expected (entry : FilePath) (source : Option String) (tab : Table) (label key : String) :=
  replacement entry source label <|> available entry tab label key

variable {entry : FilePath} {source : Option String} {tab : Table}
  {label key : String} {doc : Traversal.Document}

theorem supplied (hit : available entry tab label key = some value) :
    (filesystem entry source tab standalone saved).read caller site label key =
      pure ⟨(replacement entry source label).getD value,none⟩ := by
  unfold available at hit
  simp only [filesystem,hit]
  rfl

private theorem overridden (run : Passed ((filesystem entry source tab standalone saved).read caller site label key) u doc v)
    (hit : replacement entry source label = some value) : doc.text = value := by
  unfold replacement basename at hit
  simp only [filesystem,hit] at run
  repeat' first
    | (cases (Passed.given.mp run).1; rfl)
    | obtain ⟨_,_,_,run⟩ := Passed.bind_iff.mp run
    | split at run

theorem preferred (run : Passed ((filesystem entry source tab standalone saved).read caller site label key) u doc v)
    (got : expected entry source tab label key = some val) : doc.text = val := by
  cases found : replacement entry source label with
  | some v =>
    simp [expected,found] at got
    exact (overridden run found).trans got
  | none =>
    simp [expected,found] at got
    rw [supplied got,found] at run
    cases (Passed.given.mp run).1
    rfl

theorem Input.overlay {unit : UnitSource} (r : Input (filesystem entry source tab standalone saved) unit)
    (hit : expected entry source tab unit.label unit.path = some val) : unit.source = val :=
  r.chosen.trans (preferred r.source hit)

theorem Input.external {unit : UnitSource} (r : Input (filesystem entry source tab standalone saved) unit)
    (hit : available entry tab unit.label unit.path = some val) : r.doc.original = none := by
  have run := r.source
  rw [supplied hit] at run
  exact congrArg Traversal.Document.original (Passed.given.mp run).1.symm

end Lexical

end ViveProofs.Diagnostics.Editor
