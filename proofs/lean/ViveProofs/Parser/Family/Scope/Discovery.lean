-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Local
import Vive.Source.Module.Files

/-! The source loader discovers templates in captured files whose
    physical rows include a definition keyword. When paths repeat,
    the last participating source provides the retained table. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files FamilyInventory)
open Vive.Source.Rows renaming Row → SourceRow
open Vive.Surface.Frame (declarationFamilies DeclarationFamilies)
open Vive.Surface.Frame.FamilyDirective (defines)
open CoreSyntax.File (Document Stream Authored)
open Text (window Suffix width)
open Collection (Collected)
open Std (HashMap)

namespace Scope

def Candidate (src : String) (row : SourceRow) :=
  let chars := row.slice.toString.toList
  ∃ rest, Text.Suffix src row.slice.startPos.byteIdx (chars ++ rest) ∧ Directive.Definition chars rest

private theorem raw (h : Authored src row) : defines row.slice ↔ Candidate src row := by
  rw [←h.window]
  constructor
  · intro hit
    obtain ⟨rest,whole⟩ := h.spelling
    exact ⟨rest,whole,(Directive.defines_iff whole).mp hit⟩
  · rintro ⟨rest,whole,hit⟩
    exact (Directive.defines_iff whole).mpr hit

def Participates (source : String) :=
  ∃ lines last, Document source lines last ∧ ∃ row ∈ lines, Candidate source row

theorem participates_iff : Vive.Source.Rows.any src defines ↔ Participates src := by
  constructor
  · intro h
    obtain ⟨lines,last,doc⟩ := Document.exists src
    obtain ⟨row,member,yes⟩ := doc.any_iff.mp h
    exact ⟨lines,last,doc,row,member,(raw (Stream.authored doc (Suffix.start src) row member)).mp yes⟩
  · rintro ⟨_,_,doc,row,member,yes⟩
    exact doc.any_iff.mpr ⟨row,member,(raw (Stream.authored doc (Suffix.start src) row member)).mpr yes⟩

def Provider (key : String) (pair : String × String) (fs : DeclarationFamilies) :=
  pair.1 = key ∧ Participates pair.2 ∧ Collected key pair.2 fs

private theorem inspect_iff (h : FamilyInventory.read m item = .ok out) (key : String) (fs) :
    out.1[key]? = some fs ↔ Prefer (Provider key item) (m.1[key]? = some ·) fs := by
  obtain ⟨file,src⟩ := item
  unfold FamilyInventory.read at h
  dsimp only at h
  split at h
  next yes =>
    obtain ⟨defs,read,eq⟩ := Vive.Core.Result.bind_ok h
    cases eq
    change declarationFamilies file src = .ok defs at read
    have used := participates_iff.mp yes
    by_cases self : file = key
    · subst file; simp [Prefer,Empty,Provider,used,←Collection.collected_iff,read]
    · simp [Prefer,Empty,Provider,self,HashMap.getElem?_insert]
  next no =>
    cases h
    simp [Prefer,Empty,Provider,mt participates_iff.mpr no]

def Available (files : Files) (path : String) (fs : DeclarationFamilies) := Last (Provider path) files.texts fs

theorem available_iff {files : Files} (run : files.availableFamilies = .ok env) :
    env[key]? = some fs ↔ Available files key fs := by
  unfold Files.availableFamilies Files.discoverFamilies at run
  obtain ⟨m,read,eq⟩ := Vive.Core.Result.bind_ok (next := fun s : FamilyInventory => .ok s.1) run
  cases eq
  have h := foldM (f:=FamilyInventory.read) (pick:=Provider key)
    (lookup:=fun (s : FamilyInventory) value => s.1[key]? = some value)
    (fun _ _ _ step => inspect_iff step key) read (v:=fs)
  exact h.trans (Search.no_initial (by simp [Empty]))

end Scope

end ViveProofs.Parser.Family
