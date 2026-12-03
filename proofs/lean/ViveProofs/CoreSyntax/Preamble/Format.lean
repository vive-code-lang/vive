-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Preamble.Name
import ViveProofs.CoreSyntax.File.Complete

/-! File format dispatch at the public source reader. An explicit
    frame preamble selects the frame path immediately. An ordinary
    module selects it when the complete mixed scan contains a place
    declaration. Other module starts use the value parser. -/
namespace ViveProofs.CoreSyntax.Preamble
open Vive.Surface (lexFrame)
open Vive.Surface.Frame (explicitModule isModule typedHeads moduleName)
open Vive.Surface.Preamble (name?)
open Grammar.Lexer (Scan)

def Declared (framed : Bool) (src : List Char) := ∃ name, Header framed src name

def Places (src : List Char) :=
  ∃ ts : Array Vive.Surface.Token, Scan true "" (.atPosition 1 1) src (.ok ts.toList) ∧ typedHeads ts

def Framed (src : List Char) := Declared true src ∨ Declared false src ∧ Places src

def Scalar (src : List Char) := ¬Framed src ∧ ValueStart src

def Physical (src : List Char) := ¬Framed src ∧ ¬ValueStart src

theorem declared_iff (text : String) (f : Bool) : (name? text f).isSome ↔ Declared f text.toList := by
  simp only [Option.isSome_iff_exists,Declared,name_iff]

theorem explicit_iff (text : String) : explicitModule text ↔ Declared true text.toList := declared_iff text true

theorem places_iff (text : String) : (lexFrame "" text 1).toOption.any typedHeads ↔ Places text.toList := by
  unfold Places lexFrame
  simp only [←Grammar.Lexer.lexMixed_ok_iff]
  cases Vive.Surface.lexMixed "" text 1 <;> simp [Except.toOption]

theorem framed_iff (text : String) : isModule text ↔ Framed text.toList := by
  simp only [isModule,Framed,Bool.or_eq_true,Bool.and_eq_true,explicit_iff,declared_iff,places_iff]

theorem surface_iff (text : String) : Vive.Source.isSurface text ↔ ValueStart text.toList := value_iff text

theorem scalar_iff (text : String) : (!isModule text && Vive.Source.isSurface text) ↔ Scalar text.toList := by
  simp only [Scalar,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,framed_iff,surface_iff]

theorem physical_iff (text : String) : (!isModule text && !Vive.Source.isSurface text) ↔ Physical text.toList := by
  simp only [Physical,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,framed_iff,surface_iff]

/-- Select the complete physical header and body walks from the
    scalar spelling of the initial source. -/
theorem physical_parse (p : Physical text.toList) : Vive.Source.parse text file = .ok m ↔ File.Complete text file {} m := by
  have both := (physical_iff _).mpr p
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at both
  exact File.parse_complete both.1 both.2

theorem name_selection (path text : String) :
    moduleName path text = .ok name ↔
      Header true text.toList name ∨ (¬Declared true text.toList ∧
        (Header false text.toList name ∨ (¬Declared false text.toList ∧ name = ((System.FilePath.mk path).fileStem).getD path))) := by
  simp only [moduleName,←name_iff,←declared_iff]
  cases name? text true <;> cases name? text false <;> simp [pure,Except.pure,eq_comm]

end ViveProofs.CoreSyntax.Preamble
