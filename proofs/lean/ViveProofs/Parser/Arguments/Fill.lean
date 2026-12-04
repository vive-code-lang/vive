-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Suffix
import ViveProofs.Grammar.Integer
import ViveProofs.Text.Prefix

/-! A logical call can forward remaining inputs or fill them with one
    scalar literal. The minus token belongs to the numeric literal. -/
namespace ViveProofs.Parser
open Vive.Surface
open Vive.Surface.Parser (primary)
open Grammar.Lexical (Integer)

inductive FillLiteral (negative : Bool) (s : Cursor) : Expr → Prop
  | integer (digit : (token s).text.front.isDigit) (plain : (token s).isDecimal = false)
      (num : Integer (token s).text n) : FillLiteral negative s (.literal (token s).toSite n)
  | decimal (dec : (token s).isDecimal) : FillLiteral negative s (.name (token s))
  | boolean (pos : negative = false) (bool : (token s).text = "true" ∨ (token s).text = "false") :
      FillLiteral negative s (.boolean (token s).toSite ((token s).text == "true"))

inductive Remaining (s : Cursor) : Expr → Cursor → Prop
  | bare (close : (token (advance s)).text = ")" ∨ (token (advance s)).text = ",") :
      Remaining s (.name (token s)) (advance s)
  | pos (value : FillLiteral false (advance s) val) :
      Remaining s (.unary (token s) val) (advance (advance s))
  | neg (minus : (token (advance s)).text = "-") (value : FillLiteral true (advance (advance s)) val) :
      Remaining s (.unary (token s) (.unary (token (advance s)) val)) (advance (advance (advance s)))

theorem Remaining.span (h : Remaining s e t) : Span s t := by
  cases h
  · exact .advance
  · exact Span.advance.trans .advance
  · exact (Span.advance.trans .advance).trans .advance

private theorem numeric (d : (token s).text.front.isDigit) :
    Reads (primary (token s) true (token s).text) s e t ↔
      (if (token s).isDecimal then e = .name (token s)
       else ∃ n, Integer (token s).text n ∧ e = .literal (token s).toSite n) ∧ t = advance s := by
  have unquoted : (token s).text.startsWith "\"" = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨tail,eq⟩ := (Text.startsWith_iff _ _).mp h
    have same : (token s).text = String.mk ('"' :: tail) := by
      change (token s).text.toList = '"' :: tail at eq
      rw [←eq]; rfl
    rw [same] at d
    contradiction
  have num (u v t) : Reads (number (token s)) u v t ↔ Integer (token s).text v ∧ u = t :=
    finish_iff.symm.trans (Grammar.Lexical.number_iff ..)
  rw [primary] <;> try solve | intro h; rw [h] at d; contradiction
  cases dec : (token s).isDecimal <;>
    simp [d,unquoted,num,eq_comm,and_assoc,exists_and_left] <;> simp [and_comm,and_left_comm,and_assoc]

private def permitted (negative : Bool) (s : Cursor) :=
  (token s).text.front.isDigit || (!negative && ((token s).text == "true" || (token s).text == "false"))

private theorem truth (h : (token s).text = "true" ∨ (token s).text = "false") :
    Reads (primary (token s) true (token s).text) s e t ↔
      e = .boolean (token s).toSite ((token s).text == "true") ∧ t = advance s := by
  rcases h with h | h <;> rw [h,primary] <;> simp [h,eq_comm,and_comm]

private theorem fill_iff : permitted negative s ∧ Reads (primary (token s) true (token s).text) s e t ↔
    FillLiteral negative s e ∧ t = advance s := by
  simp only [permitted,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq]
  constructor
  · rintro ⟨d | ⟨pos,word⟩,read⟩
    · obtain ⟨value,rfl⟩ := (numeric d).mp read
      split at value
      · subst e; exact ⟨.decimal (by assumption),rfl⟩
      · obtain ⟨_,num,rfl⟩ := value
        exact ⟨.integer d (Bool.eq_false_iff.mpr (by assumption)) num,rfl⟩
    · obtain ⟨rfl,rfl⟩ := (truth word).mp read
      exact ⟨.boolean pos word,rfl⟩
  · rintro ⟨value,rfl⟩
    cases value with
    | integer d plain num => exact ⟨.inl d, (numeric d).mpr ⟨by simp [plain,num],rfl⟩⟩
    | decimal dec =>
      have d := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp dec).1).1
      exact ⟨.inl d, (numeric d).mpr ⟨by simp [dec],rfl⟩⟩
    | boolean pos word => exact ⟨.inr ⟨pos,word⟩,(truth word).mpr ⟨rfl,rfl⟩⟩

def CallActual (logical : Bool) (child : ExprRule) : ExprRule := fun m s e t =>
  if logical && (token s).text == ".." then Remaining s e t else child m s e t

theorem argument_iff : Reads (Parser.argument mode) s e t ↔ CallActual mode ReadExpr 1 s e t := by
  rw [Parser.argument]
  simp only [CallActual,reads_bind,reads_peek,and_assoc,exists_and_left,exists_eq_left']
  split
  · rename_i dots
    have := (Bool.and_eq_true_iff.mp dots).1
    subst mode
    simp only [pure_bind, reads_bind, reads_take, reads_peek, and_assoc, exists_and_left, exists_eq_left']
    rw [reads_ite, accept_bind]
    simp only [reads_ite,reads_bind,reads_peek,reads_syntaxError,reads_pure,
      and_assoc,exists_and_left,exists_eq_left',false_and,exists_false,and_false,or_false,↓reduceIte,Bool.false_eq_true]
    constructor
    · rintro (⟨end_,rfl,rfl⟩ | ⟨_,⟨minus,valid,_,_,read,rfl,rfl⟩ | ⟨_,valid,_,_,read,rfl,rfl⟩⟩)
      · exact .bare (by simpa using end_)
      · obtain ⟨val,rfl⟩ := fill_iff.mp ⟨valid,read⟩
        exact .neg minus val
      · obtain ⟨val,rfl⟩ := fill_iff.mp ⟨valid,read⟩
        exact .pos val
    · intro h
      cases h with
      | bare close => exact .inl ⟨by simpa using close,rfl,rfl⟩
      | pos value =>
        obtain ⟨valid,read⟩ := fill_iff.mpr ⟨value,rfl⟩
        have start : (token (advance s)).text ∉ [")",",","-"] := by
          simp only [List.mem_cons,List.not_mem_nil,or_false]
          rintro (w | w | w) <;> unfold permitted at valid <;> rw [w] at valid <;> contradiction
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at start
        exact .inr ⟨by simp [start.1,start.2.1],.inr ⟨start.2.2,valid,_,_,read,rfl,rfl⟩⟩
      | neg minus value =>
        obtain ⟨valid,read⟩ := fill_iff.mpr ⟨value,rfl⟩
        exact .inr ⟨by simp [minus],.inl ⟨minus,valid,_,_,read,rfl,rfl⟩⟩
  · simp [ReadExpr]

end ViveProofs.Parser
