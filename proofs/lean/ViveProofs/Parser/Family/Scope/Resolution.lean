-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Imports

/-! A lookup during source expansion selects the local definition
    when present, followed in priority by directly imported sources
    in their saved dependency order. The member's definition still
    determines its home path, mode and original body. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files)
open Vive.Surface.Frame (DeclarationFamily)
open Collection (Origin)

namespace Scope

def Resolved (files : Files) (file text name : String) (member : DeclarationFamily) :=
  Prefer (Origin file text name) (Imported files file name) member

theorem resolved_iff {files : Files} (table : files.availableFamilies = .ok inventory)
    (scope : prepare file text (files.importedFamilies inventory file) = .ok visible) :
    visible[name]? = some d ↔ Resolved files file text name d := by
  rw [(layers_iff.mp scope).lookup]
  simp only [Resolved,Prefer,imported_iff table]

theorem Resolved.source (h : Resolved files file text name d) :
    (d.file = file ∧ Origin file text name d) ∨
      (Empty (Origin file text name) ∧ d.file ∈ files.dependencies.getD file [] ∧
        ∃ src, (d.file,src) ∈ files.texts ∧ Origin d.file src name d) := by
  rcases h with own | ⟨absent,imported⟩
  · exact .inl ⟨own.parameters.1,own⟩
  · exact .inr ⟨absent,imported.source⟩

theorem Resolved.authored (included : (file,text) ∈ files.texts) (h : Resolved files file text name d) :
    ∃ src, (d.file,src) ∈ files.texts ∧ Origin d.file src name d := by
  rcases h.source with ⟨same,own⟩ | ⟨_,_,origin⟩
  · rw [same]; exact ⟨text,included,own⟩
  · exact origin

theorem Resolved.direct (h : Resolved files file text name d) : d.file = file ∨ d.file ∈ files.dependencies.getD file [] := by
  rcases h.source with own | imported
  · exact .inl own.1
  · exact .inr imported.2.1

theorem Resolved.distinct (h : Resolved files file text name d) : d.parameters.toList.Nodup := by
  rcases h.source with ⟨_,src⟩ | ⟨_,_,_,_,src⟩ <;> exact src.parameters.2.2.1

end Scope

end ViveProofs.Parser.Family
