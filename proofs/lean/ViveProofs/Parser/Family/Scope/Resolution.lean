-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Published

/-! A lookup during source expansion selects the local definition
    when present, followed in priority by directly imported sources
    in their saved dependency order and then a unique re-export. The member's definition still
    determines its home path, mode and original body. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files)
open Vive.Surface.Frame (DeclarationFamily)
open Collection (Origin)

namespace Scope

def Resolved (files : Files) (file text name : String) (member : DeclarationFamily) :=
  Prefer (Origin file text name) (Visible files file name) member

def Imports (files : Files) (path : String) (deps : Vive.Surface.Frame.TemplateScope) :=
  ∀ n d, deps.lookup? n = some d ↔ Visible files path n d

theorem resolved_iff (names : Imports files file deps) (scope : prepare file text deps = .ok visible) :
    visible.lookup? name = some d ↔ Resolved files file text name d := by
  rw [(layers_iff.mp scope).lookup]
  simp only [Resolved,Prefer,show ∀ n d, deps.lookup? n = some d ↔ Visible files file n d from names]

theorem Resolved.source (h : Resolved files file text name d) :
    (d.file = file ∧ Origin file text name d) ∨
      (Empty (Origin file text name) ∧ Accessible files file d.file ∧
        ∃ src, (d.file,src) ∈ files.texts ∧ Origin d.file src name d) := by
  rcases h with own | ⟨absent,imported⟩
  · exact .inl ⟨own.parameters.1,own⟩
  · exact .inr ⟨absent,imported.source⟩

theorem Resolved.authored (included : (file,text) ∈ files.texts) (h : Resolved files file text name d) :
    ∃ src, (d.file,src) ∈ files.texts ∧ Origin d.file src name d := by
  rcases h.source with ⟨same,own⟩ | ⟨_,_,origin⟩
  · rw [same]; exact ⟨text,included,own⟩
  · exact origin

theorem Resolved.accessible (h : Resolved files file text name d) : d.file = file ∨ Accessible files file d.file := by
  rcases h.source with own | imported
  · exact .inl own.1
  · exact .inr imported.2.1

theorem Resolved.distinct (h : Resolved files file text name d) : d.names.toList.Nodup := by
  rcases h.source with ⟨_,src⟩ | ⟨_,_,_,_,src⟩ <;> exact src.parameters.2.2.1

end Scope

end ViveProofs.Parser.Family
