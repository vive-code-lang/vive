-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Discovery

/-! Match each canonical template key with its defining declaration.
    The name inside an importing scope can differ from both. -/
namespace ViveProofs.Parser.Family.Scope
open Vive.Source (Files FamilyMap)
open Vive.Surface.Frame (DeclarationFamily DeclarationFamilies)
open Collection (Origin)

def issuedKey (files : Files) (file name : String) :=
  (files.names.getD file {}).own.templates.getD name name

def issued (files : Files) (table : FamilyMap) :=
  table.toList.flatMap fun (file,defs) =>
    defs.toList.map fun (name,d) => (issuedKey files file name,d)

def Registered (files : Files) (table : FamilyMap) (key : String) (d : DeclarationFamily) :=
  Last (fun row v => row.1 = key ∧ row.2 = v) (issued files table) d

abbrev registry (files : Files) (table : FamilyMap) : DeclarationFamilies :=
  table.fold (fun index file defs =>
    defs.fold (fun acc name row => acc.insert (issuedKey files file name) row) index) {}

theorem registry_iff (files : Files) (table : FamilyMap) :
    (registry files table)[key]? = some d ↔ Registered files table key d := by
  let store := fun (s : DeclarationFamilies) (row : String × DeclarationFamily) => s.insert row.1 row.2
  have collect : registry files table = (issued files table).foldl store {} := by
    simp only [registry,issued,store,Std.HashMap.fold_eq_foldl_toList,List.flatMap,List.foldl_flatten,List.foldl_map]
  rw [collect]
  let pick := fun (row : String × DeclarationFamily) v => row.1 = key ∧ row.2 = v
  let lookup := fun (s : DeclarationFamilies) v => s[key]? = some v
  have one (s row v) : lookup (store s row) v ↔ Prefer (pick row) (lookup s) v := by
    by_cases hit : row.1 = key <;> simp [lookup,store,pick,Prefer,Empty,Std.HashMap.getElem?_insert,hit]
  exact (fold one).trans (Search.no_initial (by simp [Empty,lookup]))

theorem Registered.source (loaded : files.availableFamilies = .ok table) (h : Registered files table key d) :
    ∃ text name, (d.file,text) ∈ files.texts ∧ issuedKey files d.file name = key ∧ Origin d.file text name d := by
  obtain ⟨row,present,selected,same⟩ := Last.hit h
  obtain ⟨⟨file,defs⟩,available,rows⟩ := List.mem_flatMap.mp present
  obtain ⟨⟨name,decl⟩,defined,rfl⟩ := List.mem_map.mp rows
  change decl = d at same
  subst decl
  have found := (available_iff loaded).mp (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp available)
  obtain ⟨⟨path,text⟩,member,equal,_,source⟩ := Last.hit found
  change path = file at equal
  subst path
  have read := (Collection.lookup_iff (Collection.collected_iff.mpr source)).mp
    (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp defined)
  rw [read.parameters.1]
  exact ⟨text,name,member,selected,read⟩

end ViveProofs.Parser.Family.Scope
