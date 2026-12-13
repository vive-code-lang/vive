-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Imports
import ViveProofs.CoreSyntax.Header.Names
import ViveProofs.Text.Suffix

/-! Lowered import words retain the physical target and optional qualifier.
    Source selections are bound before these words reach Core. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (FileImport)
open Header (Name)

def Path (name : String) := (∃ stem, name.toList = stem ++ ".vive".toList) ∨ '/' ∈ name.toList

theorem path_iff (name : String) : (name.endsWith ".vive" || name.contains '/') ↔ Path name := by
  simp only [Bool.or_eq_true,Text.endsWith_iff,Text.contains_iff,Path]

inductive Form (line : Nat) : List String → FileImport → Prop where
  | aliased : Form line ["import",name,"as",alias]
      {name,alias := some alias,line,relative := FileImport.isPath name}
  | direct (path : Path name) : Form line ["import",name] {name,alias := none,line,relative := true}

theorem form_iff (line : Nat) : FileImport.parse? line ws = some dep ↔ Form line ws dep := by
  constructor
  · intro hit
    unfold FileImport.parse? at hit
    split at hit
    · cases hit; exact .aliased
    · split at hit
      · rename_i p
        cases hit
        exact .direct ((path_iff _).mp p)
      · cases hit
    · cases hit
  · intro h
    cases h with
    | aliased => rfl
    | direct p => simp [FileImport.parse?,FileImport.isPath,(path_iff _).mpr p]

theorem Form.number (h : Form n ws dep) : dep.line = n := by cases h <;> rfl

/-- Qualifiers are single, case-sensitive identifiers. -/
theorem qualifier_iff : Vive.Source.qualifierError? a = none ↔ Name a := by
  simp [Vive.Source.qualifierError?,Name,Grammar.Lexical.name_iff]

end ViveProofs.CoreSyntax.Import
