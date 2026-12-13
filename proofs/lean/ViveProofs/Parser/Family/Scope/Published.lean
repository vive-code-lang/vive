-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Imports
import Vive.Analysis.Associations.Map
import ViveProofs.Optimization.Parameters.Overrides

/-! A direct lookup must name a lexical grant for the exact issued
    key. An importing alias never changes the body or defining file. -/
namespace ViveProofs.Parser.Family.Scope
open Vive.Source (Files FamilyMap)
open Vive.Surface.Frame (DeclarationFamily DeclarationFamilies TemplateScope)
open Collection (Origin)
open Std (HashMap)

private theorem filtered (m : DeclarationFamilies) (keep : String → DeclarationFamily → Bool) :
    (m.filter keep)[name]? = some d ↔ m[name]? = some d ∧ keep name d := by
  open Std.DHashMap.Internal in
  let raw : Raw₀ String (fun _ => DeclarationFamily) := ⟨m.inner.val,m.inner.property.size_buckets_pos⟩
  have entry (t : DeclarationFamilies) : t[name]? = some d ↔ ⟨name,d⟩ ∈ toListModel t.inner.val.buckets := by
    change Std.DHashMap.Const.get? t.inner name = some d ↔ _
    rw [Std.DHashMap.Const.get?_eq_get?,←Std.DHashMap.mem_toList_iff_get?_eq_some,Std.DHashMap.toList,Raw.toList_eq_toListModel]
  rw [entry,entry]
  change ⟨name,d⟩ ∈ toListModel (raw.filter keep).1.buckets ↔ _
  rw [Raw₀.toListModel_filter.mem_iff,List.mem_filter]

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
  · let scopes := files.names.map fun _ names =>
      names.templates.filterMap fun _ key => (registry files table)[key]?
    change ((scopes.getD file {}).filter _)[name]? = some d ↔ _
    rw [filtered]
    simp only [Bool.not_eq_true',HashMap.contains_eq_isSome_getElem?]
    simp only [scopes,Granted,HashMap.getD_eq_getD_getElem?,Vive.Analysis.Associations.lookup_map]
    cases files.names[file]? with
    | none => simp
    | some names => simp [Optimization.Parameters.Overrides.filterMap,Option.bind_eq_some,registry_iff]

theorem Visible.source (h : Visible files file name d) :
    ∃ text original, (d.file,text) ∈ files.texts ∧
      (files.names.getD file {}).templates[name]? = some (issuedKey files d.file original) ∧
      Origin d.file text original d := by
  obtain ⟨table,loaded,⟨key,selected,reg⟩,_⟩ := h
  obtain ⟨text,original,mem,eq,src⟩ := reg.source loaded
  exact ⟨text,original,mem,by rw [eq]; exact selected,src⟩

end ViveProofs.Parser.Family.Scope
