-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operands.Assembly
import ViveProofs.Grammar.Shapes

/-! EBNF derivations for complete physical operand spellings. -/
namespace ViveProofs.Parser.Operands
open Vive.Surface

open Grammar (Supplies Rule Rules Derives)
open Grammar.Lexer (Lexeme WordChar Punctuation Run)
open Grammar.Lexical (vocabulary)

def frameClasses := ["CORE-NAME","INT","BYTE-STRING","FLOAT"]

private theorem frame_spelling (h : k ∈ frameClasses) : k ≠ "FRAGMENT-TOKEN" := by
  rintro rfl
  simp [frameClasses] at h

private def marks := [".","..","+","-"]

private def shape : Rule := .seq (.ref "frame-part") (.many (.ref "frame-part"))

/-- The exact alternatives needed to admit entire physical spellings,
    including names and numbers whose lexing splits them into pieces. -/
def wordShapes : Rules :=
  ("frame-word",shape) :: (frameClasses.map fun k => ("frame-part", Rule.token k)) ++
    marks.map fun c => ("frame-part",Rule.literal c)

private def Part (t : Token) := (∃ k ∈ frameClasses, vocabulary.token k t) ∨ t.text ∈ marks

private theorem mark_of (ok : Punctuation true xs) (alphabet : Run WordChar xs) : String.mk xs ∈ marks := by
  cases ok with
  | one hit =>
    have all : ∀ c ∈ Grammar.Lexer.singles ++ ['$'], WordChar c → String.mk [c] ∈ marks := by decide
    apply all _ _ (alphabet _ (List.mem_cons_self ..))
    rcases hit with present | ⟨_, h⟩
    · exact List.mem_append_left _ present
    · rw [h]; simp
  | @two c d hit =>
    have all : ∀ p ∈ Grammar.Lexer.doubles, WordChar p.1 → WordChar p.2 → String.mk [p.1,p.2] ∈ marks := by decide
    exact all (c,d) hit (alphabet c (by simp)) (alphabet d (by simp))
  | three => exact ((by decide : ¬WordChar '%') (alphabet _ (by simp))).elim
  | inclusive => exact ((by decide : ¬WordChar '=') (alphabet _ (by simp))).elim

private theorem part_of {t : Token} (ok : Lexeme true t.text.toList) (alphabet : Run WordChar t.text.toList) : Part t := by
  have physical := ok.physical
  generalize eq : t.text.toList = xs at ok alphabet
  cases ok with
  | name n =>
    refine .inl ⟨"CORE-NAME",by decide,(Grammar.Lexical.core_name_iff t).mpr (physical.mpr (.inl ?_))⟩
    rw [←eq] at n
    exact n
  | number numeric =>
    rw [←eq] at numeric
    cases numeric with
    | integer i => exact .inl ⟨"INT",by decide,(Grammar.Lexical.int_iff t).mpr i⟩
    | float f => exact .inl ⟨"FLOAT",by decide,(Grammar.Lexical.float_iff t).mpr f⟩
  | punctuation h =>
    have allowed := mark_of h alphabet
    rw [←eq] at allowed
    exact .inr allowed
  | binary _ => exact ((by decide : ¬WordChar '"') (alphabet _ (by simp))).elim
  | quoted _ q tail =>
    have first := alphabet _ (List.mem_cons_self ..)
    rcases q with rfl | rfl <;> contradiction

private theorem Part.derives (part : Part t) (forms : Supplies g wordShapes) :
    Derives g vocabulary (.ref "frame-part") [t] := by
  rcases part with ⟨kind,m,ok⟩ | mark
  · exact forms _ (.token kind) (by simp [wordShapes,m]) _ (.token ok)
  · exact forms _ (.literal t.text) (by simp [wordShapes,mark]) _ (.literal (by simp [vocabulary]))

private theorem parts (forms : Supplies g wordShapes) (live : body ≠ []) (parts : ∀ t ∈ body, Part t) :
    Derives g vocabulary (.ref "frame-word") body := by
  have rest (items : List Token) (ok : ∀ t ∈ items, Part t) : Derives g vocabulary (.many (.ref "frame-part")) items := by
    induction items with
    | nil => exact .nil
    | cons t ts ih =>
      exact .more ((ok t (by simp)).derives forms) (ih (List.forall_mem_cons.mp ok).2)
  cases body with
  | nil => contradiction
  | cons t ts =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp parts
    exact forms _ shape (by simp [wordShapes]) _ (.seq (head.derives forms) (rest ts tail))

private theorem derived {t : Token} (forms : Supplies g wordShapes) (kind : k ∈ frameClasses) (valid : vocabulary.token k t)
    (scanned : lexMixed path t.text line = .ok tokens) :
    Derives g vocabulary (.ref "frame-word") tokens.toList.dropLast := by
  rcases Grammar.Lexer.class_form (frame_spelling kind) valid with bare | quoted
  · obtain ⟨body,ok,live,eq⟩ := bare.tokens path line
    cases Except.ok.inj (scanned.symm.trans ok)
    simp only [List.toList_toArray,List.dropLast_concat]
    apply parts forms live
    intro tok inside
    have stream := Grammar.Lexer.lexMixed_located ok
    refine part_of (stream.tokens.2 tok (by simpa using inside)).2.form ?_
    intro c raw
    apply bare.2 c
    rw [eq]
    exact List.mem_flatMap.mpr ⟨_,inside,raw⟩
  · cases Except.ok.inj (scanned.symm.trans (quoted.tokens path line))
    change Derives g vocabulary (.ref "frame-word") [(Site.atPosition line 1).token t.text]
    exact parts forms (by simp) (by simp; exact .inl ⟨k,kind,valid⟩)

/-- A complete spelling from the four physical classes is an EBNF
    frame-word on the original scanner tokens. The production operand
    reader consumes those same pieces and recovers their value. -/
theorem frame_word {t : Token} (forms : Supplies g wordShapes) (kind : k ∈ frameClasses)
    (h : vocabulary.token k t) (path : String) (line : Nat) :
    ∃ tokens, lexMixed path t.text line = .ok tokens ∧
      Derives g vocabulary (.ref "frame-word") tokens.toList.dropLast ∧
      Reads (Frame.parseWord [",",")"]) {path,tokens} (Frame.symbolText t) {path,tokens,pos := tokens.size-1} := by
  obtain ⟨tokens,scan,read⟩ := class_word (frame_spelling kind) h path line
  exact ⟨tokens,scan,derived forms kind h scan,read⟩

end ViveProofs.Parser.Operands
