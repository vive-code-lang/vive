-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Scope
import ViveProofs.Text.Suffix
import ViveProofs.Text.Split

namespace ViveProofs.CodeColumns

open Vive.Surface.Frame
open Vive.Surface (Token)

open Vive.Surface.Frame.CodeColumns
open Grammar.Lexical (Name name_iff)
open Vive.Core.IR (WordWidth)

namespace Scope

def type_ (w : WordWidth) := typeName (.unsigned w)
def familyName (f : String) (mask : Bool) := if mask then f ++ ".mask" else f
def spec (w : WordWidth) (f : String) (mask := false) := type_ w ++ "<" ++ familyName f mask ++ ">"
def named (k : String) (w : WordWidth) (f : String) (mask := false) := k ++ ":" ++ spec w f mask
def ordinary (k : String) (w : WordWidth) := k ++ ":" ++ type_ w

private theorem before (h : Name k) : '<' ∉ k.toList := h.excludes (by
  unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
  decide)

private theorem noColon (w : WordWidth) : ':' ∉ (type_ w).toList := by cases w <;> decide
private theorem noOpen (w : WordWidth) : '<' ∉ (type_ w).toList := by cases w <;> decide
private theorem storageName (w : WordWidth) : WordWidth.storageName (type_ w) = type_ w := by
  cases w <;> decide

private theorem unsigned (w : WordWidth) : (type_ w).startsWith "u" := by
  apply (Text.startsWith_iff ..).mpr
  exact ⟨(suffix w).toList,rfl⟩

private theorem cut (f : String) : (f ++ ">").dropRight 1 = f := by
  have eq : (f ++ ">").toList = f.toList ++ ['>'] := by simp
  exact Text.dropRight_of_append eq

private theorem familyRole_name {f : String} (plain : ¬f.endsWith ".mask") (mask : Bool) : familyRole (familyName f mask) = (f,mask) := by
  cases mask with
  | false => simp [familyRole,familyName,plain]
  | true =>
    have post : (f ++ ".mask").endsWith ".mask" := (Text.endsWith_iff ..).mpr ⟨f.toList,by simp⟩
    have eq : (f ++ ".mask").toList = f.toList ++ ['.','m','a','s','k'] := by simp
    have trim := Text.dropRight_of_append eq
    change (f ++ ".mask").dropRight 5 = f at trim
    simp [familyRole,familyName,post,trim]

/-- The optional mask marker follows the entire path. A protected
    component named `mask` remains part of the selected catalog. -/
theorem path (w : WordWidth) (family : Codes.FamilyName (Vive.Source.labelPath f) true)
    (plain : ¬f.endsWith ".mask") (bare : '<' ∉ f.toList) (mask := false) :
    storage (spec w f mask) = (type_ w, some (Vive.Source.labelPath f,mask)) := by
  have less : '<' ∉ (familyName f mask).toList := by
    cases mask <;> simp [familyName] <;> exact bare
  have split_ : (spec w f mask).splitOn "<" = [type_ w,familyName f mask ++ ">"] :=
    (Text.splitOn_two _ '<').mpr ⟨by simp [spec],noOpen w,by simp; exact less⟩
  have end_ : (familyName f mask ++ ">").endsWith ">" :=
    (Text.endsWith_iff ..).mpr ⟨(familyName f mask).toList,by simp⟩
  simp [storage,Text.field_eq,show String.singleton '<' = "<" from rfl,split_,storageName,end_,unsigned,cut,familyRole_name plain mask,
    (Codes.familyName_iff _ true).mpr family]

theorem annotated (w : WordWidth) (family : Name f) (mask := false) :
    storage (spec w f mask) = (type_ w, some (f,mask)) := by
  have name := Codes.FamilyName.simple family
  have plain : ¬f.endsWith ".mask" := by
    rintro post
    obtain ⟨_,eq⟩ := (Text.endsWith_iff ..).mp post
    apply noDot family
    rw [eq]; simp
  simpa [name.labelPath] using path w (by rw [name.labelPath]; exact name.hyphen) plain (before family) mask

theorem basic (w : WordWidth) : storage (type_ w) = (type_ w,none) := by
  have split_ : (type_ w).splitOn "<" = [type_ w] := (Text.splitOn_one _ '<').mpr ⟨rfl,noOpen w⟩
  simp [storage,Text.field_eq,show String.singleton '<' = "<" from rfl,split_,storageName]

theorem normalized (col : Name k) (family : Name f) (mask := false) :
    Assign (named k w f mask) (ordinary k w,some (f,mask)) := by
  have plain : ':' ∉ (familyName f mask).toList := by
    cases mask <;> simp [familyName] <;> exact Codes.plain family
  have split_ : (named k w f mask).splitOn ":" = [k,spec w f mask] :=
    (Text.splitOn_two _ ':').mpr ⟨by simp [named],Codes.plain col,by simp [spec]; exact ⟨noColon w,plain⟩⟩
  exact ⟨k,spec w f mask,split_,by simp [ordinary,annotated w family mask]⟩

theorem read (w : WordWidth) (col : Name k) : CodeColumns.Field name (ordinary k w) ⟨name ++ "." ++ k,k,.unsigned w⟩ := by
  refine ⟨k,type_ w,(Text.splitOn_two _ ':').mpr ⟨by simp [ordinary],Codes.plain col,noColon w⟩,?_,col,rfl⟩
  simp only [basic]; rfl

theorem angle (k : String) (w : WordWidth) (f : String) (mask := false) : (named k w f mask).contains '<' :=
  (Text.contains_iff ..).mpr (by simp [named,spec])

theorem colon (k : String) (w : WordWidth) : (ordinary k w).contains ':' :=
  (Text.contains_iff ..).mpr (by simp [ordinary])

end Scope

end ViveProofs.CodeColumns
