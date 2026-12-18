-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Imports
import ViveProofs.Optimization.Parameters.Overrides

/-! A direct lookup must name a lexical grant for the exact issued
    key. An importing alias never changes the body or defining file. -/
namespace ViveProofs.Parser.Family.Scope
open Vive.Source (Files FamilyMap)
open Vive.Surface.Frame (DeclarationFamily TemplateScope)
open Collection (Origin)
open Std (HashMap)

def Granted (files : Files) (table : FamilyMap) (file name : String) (d : DeclarationFamily) :=
  ∃ key, (files.names.getD file {}).templates[name]? = some key ∧ Registered files table key d

def Visible (files : Files) (file name : String) (d : DeclarationFamily) :=
  ∃ table, files.availableFamilies = .ok table ∧ Granted files table file name d ∧
    (table.getD file {})[name]? = none

theorem imported_iff (loaded : files.availableFamilies = .ok table) :
    ((files.templateScopes table {}).get file).lookup? name = some d ↔ Visible files file name d := by
  simp only [Visible,loaded,Except.ok.injEq,exists_eq_left']
  unfold Files.templateScopes
  split
  · rename_i empty
    have nil : table.toList = [] := by
      simpa [←HashMap.isEmpty_toList] using (Bool.and_eq_true_iff.mp empty).1
    simp [TemplateScope.lookup?,Granted,Registered,issued,nil,Last]
  · change ((files.names.getD file {}).templates.filterMap fun n key =>
      if (table.getD file {}).contains n then none else (registry files table)[key]?)[name]? = some d ↔ _
    rw [Optimization.Parameters.Overrides.filterMap]
    cases own : (table.getD file {})[name]? <;>
      simp [Granted,HashMap.contains_eq_isSome_getElem?,own,Option.bind_eq_some,registry_iff]

theorem Visible.source (h : Visible files file name d) :
    ∃ text original, (d.file,text) ∈ files.texts ∧
      (files.names.getD file {}).templates[name]? = some (issuedKey files d.file original) ∧
      Origin d.file text original d := by
  obtain ⟨table,loaded,⟨key,selected,reg⟩,_⟩ := h
  obtain ⟨text,original,mem,eq,src⟩ := reg.source loaded
  exact ⟨text,original,mem,by rw [eq]; exact selected,src⟩

end ViveProofs.Parser.Family.Scope
