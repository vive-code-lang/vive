-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Definitions

/-! Local definitions shadow lexical grants. Imported aliases preserve the
    defining file, original name, mode and body. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files)
open Vive.Surface.Frame (DeclarationFamily)
open Collection (Origin)

namespace Scope

def Resolved (files : Files) (file text name : String) (member : DeclarationFamily) :=
  Prefer (Origin file text name) (Visible files file name) member

structure Imports (files : Files) (path : String) (deps : Vive.Surface.Frame.TemplateScope) : Prop where
  direct : ∀ n d, deps.lookup? n = some d ↔ Visible files path n d
  definitions : ∀ {provider env name d}, deps.definitions[provider]? = some env →
    env[name]? = some d → Definition files provider name d

theorem imports (h : files.availableFamilies = .ok table) :
    Imports files path ((files.templateScopes table {}).get path) :=
  ⟨fun _ _ => imported_iff h, defined h⟩

theorem resolved_iff (names : Imports files file deps) (scope : prepare file text deps = .ok visible) :
    visible.lookup? name = some d ↔ Resolved files file text name d := by
  rw [(layers_iff.mp scope).lookup]
  simp only [Resolved,Prefer,names.direct]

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

def Invoked (files : Files) (file text name : String) (d : DeclarationFamily) :=
  Resolved files file text name d ∨ ∃ provider, Definition files provider name d

theorem invoked (names : Imports files path deps) (h : Layers path text deps fs)
    (hit : Declared.Present fs name d) : Invoked files path text name d := by
  rcases hit with direct | ⟨provider,env,visible,member⟩
  · exact .inl ((resolved_iff names (layers_iff.mpr h)).mp direct)
  · cases h <;> exact .inr ⟨provider,names.definitions visible member⟩

theorem Invoked.authored (h : Invoked files path text name d) (stored : (path,text) ∈ files.texts) :
    ∃ src, (d.file,src) ∈ files.texts ∧ ∃ original, Origin d.file src original d := by
  rcases h with local_ | ⟨_,src,original,member,_,origin⟩
  · exact local_.authored stored
  · exact ⟨src,member,original,origin⟩

end Scope

end ViveProofs.Parser.Family
