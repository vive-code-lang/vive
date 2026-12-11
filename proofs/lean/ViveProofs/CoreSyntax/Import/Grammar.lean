-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FileNames
import ViveProofs.CoreSyntax.Comments.Region
import ViveProofs.Text.Suffix
import ViveProofs.Text.StripPrefix

/-! A physical file import names a path with a slash or the .vive
    suffix, or supplies an explicit alias. The path, alias and
    original source line are carried into the dependency list. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (FileImport lineTokens)
open Vive.Source.Rows (Row)
open Unicode (Sentence)
open Text (Suffix window width)
open File (Authored)

def Path (name : String) := (∃ stem, name.toList = stem ++ ".vive".toList) ∨ '/' ∈ name.toList

theorem path_iff (name : String) : (name.endsWith ".vive" || name.contains '/') ↔ Path name := by
  simp only [Bool.or_eq_true,Text.endsWith_iff,Text.contains_iff,Path]

inductive Form (line : Nat) : List String → FileImport → Prop where
  | aliased : Form line ["import",name,"as",alias] ⟨name,some alias,line,false⟩
  | direct (path : Path name) : Form line ["import",name] ⟨name,none,line,false⟩

theorem form_iff (line : Nat) : FileImport.parse? line ws = some dep ↔ Form line ws dep := by
  constructor
  · intro hit
    unfold FileImport.parse? at hit
    split at hit
    · cases hit; exact .aliased
    · split at hit
      · rename_i p
        cases hit
        exact .direct ((path_iff _).mp p)
      · cases hit
    · cases hit
  · intro h
    cases h with
    | aliased => rfl
    | direct p => simp [FileImport.parse?,FileImport.isPath,(path_iff _).mpr p]

theorem Form.number (h : Form n ws dep) : dep.line = n := by cases h <;> rfl

def Written (text : String) (r : Row) (dep : FileImport) :=
  ¬Comments.Masked text r.number ∧ ∃ ws, Sentence r.slice.toString.toList ws ∧ Form r.number ws dep

theorem Written.number (h : Written text r dep) : dep.line = r.number := by
  obtain ⟨_,_,_,form⟩ := h
  exact form.number

private theorem spelling (lex : Sentence src ws) (hit : ws.head? = some "import") :
    ∃ tail, src.dropWhile Char.isWhitespace = "import".toList ++ tail := by
  induction lex with
  | eof | comment | left | right => simp at hit
  | @gap c _ _ sp _ ih =>
    have yes : Char.isWhitespace c := by simpa [Char.isWhitespace,Unicode.Whitespace,or_assoc] using sp
    rw [List.dropWhile_cons_of_pos yes]
    exact ih hit
  | word w _ =>
    have eq := congrArg String.toList (Option.some.inj hit)
    change _ :: _ = "import".toList at eq
    rw [w.split,eq]
    exact ⟨_,rfl⟩

private theorem prefixed (pos : Suffix text i (xs ++ rest))
    (word : ∃ tail, xs.dropWhile Char.isWhitespace = "import".toList ++ tail) :
    ((window text i xs).trimLeft.dropPrefix? "import".toSubstring).isSome := by
  rw [pos.trimLeft_window]
  obtain ⟨tail,e⟩ := word
  have at_ := pos.afterWhile Char.isWhitespace
  have hit := (at_.dropPrefix_window "import").mpr ⟨tail,e,rfl⟩
  rw [hit]
  rfl

theorem Written.prefix (h : Written text r dep) (a : Authored text r) :
    (r.slice.trimLeft.dropPrefix? "import".toSubstring).isSome := by
  obtain ⟨rest,at_⟩ := a.spelling
  have eq : window text r.slice.startPos.byteIdx r.slice.toString.toList = r.slice := by
    unfold window
    have end_ : r.slice.stopPos.byteIdx = r.slice.startPos.byteIdx + width r.slice.toString.toList := a.width
    rw [←end_,←a.source]
  obtain ⟨_,ws,lex,form⟩ := h
  have first : ws.head? = some "import" := by cases form <;> rfl
  have ok := prefixed at_ (spelling lex first)
  rwa [eq] at ok

end ViveProofs.CoreSyntax.Import
