-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Published

/-! Local definitions shadow lexical grants. Imported aliases preserve the
    defining file, original name, mode and body. -/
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
    (Empty (Origin file text name) ∧ ∃ src original, (d.file,src) ∈ files.texts ∧
      (files.names.getD file {}).templates[name]? = some (issuedKey files d.file original) ∧
      Origin d.file src original d) := by
  rcases h with own | ⟨absent,imported⟩
  · exact .inl ⟨own.parameters.1,own⟩
  · exact .inr ⟨absent,imported.source⟩

theorem Resolved.authored (included : (file,text) ∈ files.texts) (h : Resolved files file text name d) :
    ∃ src, (d.file,src) ∈ files.texts ∧ ∃ original, Origin d.file src original d := by
  rcases h.source with ⟨same,own⟩ | ⟨_,src,original,mem,_,origin⟩
  · rw [same]; exact ⟨text,included,name,own⟩
  · exact ⟨src,mem,original,origin⟩

theorem Resolved.distinct (h : Resolved files file text name d) : d.names.toList.Nodup := by
  rcases h.source with ⟨_,src⟩ | ⟨_,_,_,_,_,src⟩ <;> exact src.parameters.2.2.1

end Scope

end ViveProofs.Parser.Family
