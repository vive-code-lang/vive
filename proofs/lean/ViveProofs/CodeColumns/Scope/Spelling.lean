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
def spec (w : WordWidth) (f : String) := type_ w ++ "<" ++ f ++ ">"
def named (k : String) (w : WordWidth) (f : String) := k ++ ":" ++ spec w f
def ordinary (k : String) (w : WordWidth) := k ++ ":" ++ type_ w

private theorem before (h : Name k) : '<' ∉ k.toList := h.excludes (by
  unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
  decide)

private theorem noColon (w : WordWidth) : ':' ∉ (type_ w).toList := by cases w <;> decide
private theorem noOpen (w : WordWidth) : '<' ∉ (type_ w).toList := by cases w <;> decide
private theorem unsigned (w : WordWidth) : (type_ w).startsWith "u" := by
  apply (Text.startsWith_iff ..).mpr
  exact ⟨(suffix w).toList,rfl⟩

private theorem cut (f : String) : (f ++ ">").dropRight 1 = f := by
  have eq : (f ++ ">").toList = f.toList ++ ['>'] := by simp
  exact Text.dropRight_of_append eq

theorem annotated (w : WordWidth) (family : Name f) : storage (spec w f) = (type_ w, some f) := by
  have split_ : (spec w f).splitOn "<" = [type_ w,f ++ ">"] :=
    (Text.splitOn_two _ '<').mpr ⟨by simp [spec],noOpen w,by simp; exact before family⟩
  have end_ : (f ++ ">").endsWith ">" := (Text.endsWith_iff ..).mpr ⟨f.toList,by simp⟩
  simp [storage,split_,end_,unsigned,cut,(name_iff _).mpr family]

theorem basic (w : WordWidth) : storage (type_ w) = (type_ w,none) := by
  have split_ : (type_ w).splitOn "<" = [type_ w] := (Text.splitOn_one _ '<').mpr ⟨rfl,noOpen w⟩
  simp [storage,split_]

theorem normalized (col : Name k) (family : Name f) :
    Assign (named k w f) (ordinary k w,some f) := by
  have split_ : (named k w f).splitOn ":" = [k,spec w f] :=
    (Text.splitOn_two _ ':').mpr ⟨by simp [named],Codes.plain col,by simp [spec]; exact ⟨noColon w,Codes.plain family⟩⟩
  exact ⟨k,spec w f,split_,by simp [ordinary,annotated w family]⟩

theorem read (w : WordWidth) (col : Name k) : CodeColumns.Field name (ordinary k w) ⟨name ++ "_" ++ k,.unsigned w⟩ := by
  refine ⟨k,type_ w,(Text.splitOn_two _ ':').mpr ⟨by simp [ordinary],Codes.plain col,noColon w⟩,?_,col,rfl⟩
  rw [basic]; rfl

theorem angle (k : String) (w : WordWidth) (f : String) : (named k w f).contains '<' :=
  (Text.contains_iff ..).mpr (by simp [named,spec])

theorem colon (k : String) (w : WordWidth) : (ordinary k w).contains ':' :=
  (Text.contains_iff ..).mpr (by simp [ordinary])

end Scope

end ViveProofs.CodeColumns
