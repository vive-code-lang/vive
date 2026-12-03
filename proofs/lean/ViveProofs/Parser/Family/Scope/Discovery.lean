-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Local
import Vive.Source.Module

/-! The source loader discovers templates in captured files whose
    physical rows include a definition keyword. When paths repeat,
    the last participating source provides the retained table. -/
namespace ViveProofs.Parser.Family
open Vive.Source (Files FamilyMap)
open Vive.Source.Rows (Row)
open Vive.Surface.Frame (declarationFamilies DeclarationFamilies)
open Vive.Surface.Frame.FamilyDirective (defines)
open CoreSyntax.File (Document Stream Authored)
open Text (window Suffix width)
open Collection (Collected)
open Std (HashMap)

namespace Scope

private theorem raw (h : Authored src row) : defines row.slice ↔ Directive.Defines row.slice.toString := by
  have win : window src row.slice.startPos.byteIdx row.slice.toString.toList = row.slice := by
    unfold window
    have size : row.slice.stopPos.byteIdx = row.slice.startPos.byteIdx + width row.slice.toString.toList := h.width
    rw [←size,←h.source]
  obtain ⟨rest,whole⟩ := h.spelling
  have word (tag) := Directive.starts_iff (name:=tag) whole
  rw [win] at word
  simp only [defines,Bool.or_eq_true,word,Directive.Defines]

def Participates (source : String) :=
  ∃ lines last, Document source lines last ∧ ∃ row ∈ lines, Directive.Defines row.slice.toString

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

private def inspect (map : FamilyMap) (p : String × String) : Except String FamilyMap := do
  if Vive.Source.Rows.any p.2 defines then return map.insert p.1 (← declarationFamilies p.1 p.2)
  else return map

private theorem inspect_iff (h : inspect m item = .ok out) (key : String) (fs) :
    out[key]? = some fs ↔ Prefer (Provider key item) (m[key]? = some ·) fs := by
  obtain ⟨file,src⟩ := item
  unfold inspect at h
  dsimp only at h
  split at h
  next yes =>
    obtain ⟨defs,read,eq⟩ := Vive.Core.Result.bind_ok h
    cases eq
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
  change files.texts.foldlM inspect {} = _ at run
  have h := foldM (f:=inspect) (pick:=Provider key) (lookup:=fun (m : FamilyMap) value => m[key]? = some value)
    (fun _ _ _ read => inspect_iff read key) run (v:=fs)
  exact h.trans (Search.no_initial (by simp [Empty]))

end Scope

end ViveProofs.Parser.Family
