-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Discovery

/-! Direct template imports. Among dependencies offering the name,
    the last provider in the retained dependency sequence wins.
    Recover its original defining file and collection walk. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files FamilyMap)
open Vive.Surface.Frame (DeclarationFamily DeclarationFamilies)
open Collection (Origin)

namespace Scope

def Offers (files : Files) (name dep : String) (d : DeclarationFamily) :=
  ∃ ds, Available files dep ds ∧ ds[name]? = some d

theorem Offers.origin (h : Offers files name dep d) : ∃ text, (dep,text) ∈ files.texts ∧ Origin dep text name d := by
  obtain ⟨ds,choice,read⟩ := h
  obtain ⟨⟨path,text⟩,member,equal,_,source⟩ := Last.hit choice
  change path = dep at equal
  subst path
  exact ⟨text,member,(Collection.lookup_iff (Collection.collected_iff.mpr source)).mp read⟩

def Imported (files : Files) (file name : String) (d : DeclarationFamily) :=
  Last (Offers files name) (files.dependencies.getD file []) d

private def introduce (env : FamilyMap) (ds : DeclarationFamilies) (dep : String) : DeclarationFamilies :=
  match env[dep]? with
  | none => ds
  | some f => ds.union f

private theorem adopt {files : Files} (table : files.availableFamilies = .ok env) (n : String)
    (ds : DeclarationFamilies) (dep : String) (d) :
    (introduce env ds dep)[n]? = some d ↔ Prefer (Offers files n dep) (ds[n]? = some ·) d := by
  unfold introduce
  simp only [Prefer,Empty,Offers,←available_iff table]
  cases env[dep]? with
  | none => simp
  | some defs => simp only [overlay,choose,Prefer,Empty,Option.some.injEq,exists_eq_left']

theorem imported_iff {files : Files} (table : files.availableFamilies = .ok env) :
    (files.importedFamilies env file)[n]? = some d ↔ Imported files file n d := by
  let deps := files.dependencies.getD file []
  have h := fold (xs:=deps) (f:=introduce env) (s:=({} : DeclarationFamilies)) (pick:=Offers files n)
    (lookup:=fun (m : DeclarationFamilies) d => m[n]? = some d) (adopt table n) (v:=d)
  exact h.trans (Search.no_initial (by simp [Empty]))

theorem Imported.source (h : Imported files file name d) :
    d.file ∈ files.dependencies.getD file [] ∧ ∃ text, (d.file,text) ∈ files.texts ∧ Origin d.file text name d := by
  obtain ⟨dep,mem,hit⟩ := Last.hit h
  obtain ⟨text,where_,src⟩ := hit.origin
  rw [src.parameters.1]
  exact ⟨mem,text,where_,src⟩

theorem Imported.last (h : Imported files file name d) :
    ∃ left right, files.dependencies.getD file [] = left ++ d.file :: right ∧
      Offers files name d.file d ∧ Absent (Offers files name) right := by
  obtain ⟨left,dep,right,seq,hit,tail⟩ := h
  obtain ⟨_,_,decl⟩ := hit.origin
  rw [decl.parameters.1]
  exact ⟨left,right,seq,hit,tail⟩

end Scope

end ViveProofs.Parser.Family
