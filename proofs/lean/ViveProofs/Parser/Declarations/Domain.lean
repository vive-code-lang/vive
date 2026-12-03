-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Headers
import ViveProofs.Parser.Syntax

/-! S0 domains denote a closed interval of the chosen signed or unsigned
word. The reader recognizes an optional sign and decimal or hexadecimal
digits, then applies the interval and carrier requirements. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Token Cursor DeclValue number)
open Vive.Surface.Parser (signedNumber parseDomain)
open Grammar (Rule Rules Supplies)
open Grammar.Lexical (Integer)
open Grammar.Rule (literal ref)
local infixr:60 " ⋅ " => Rule.seq

private def signShape := Rule.optional (literal "-") ⋅ Rule.token "INT"
private def boundsShape := literal "=" ⋅ ref "signed-integer" ⋅ literal ".." ⋅ ref "signed-integer" ⋅ literal ";"
private def domainShape := literal "domain" ⋅ Rule.token "IDENT" ⋅ boundsShape

def domainShapes : Rules := [("signed-integer", signShape), ("domain-decl", domainShape)]

inductive Signed (s : Cursor) : Int → Cursor → Prop
  | plain (head : (token s).text ≠ "-") (value : Integer (token s).text n) :
    Signed s (Int.ofNat n) (advance s)
  | negative (minus : (token s).text = "-") (value : Integer (token (advance s)).text n) :
    Signed s (-(Int.ofNat n)) (advance (advance s))

@[local simp] private theorem reads_number : Reads (number x) s n t ↔ Integer x.text n ∧ s = t :=
  finish_iff.symm.trans (Grammar.Lexical.number_iff ..)

theorem signed_iff : Reads signedNumber s n t ↔ Signed s n t := by
  simp only [signedNumber, reads_bind, reads_take, reads_number, reads_pure, and_assoc,
    exists_and_left, exists_eq_left']
  simp [and_assoc, exists_and_left, exists_eq_left']
  constructor
  · rintro (⟨start, value, digits, rfl, rfl⟩ | ⟨start, value, digits, rfl, rfl⟩)
    · exact .plain start digits
    · exact .negative start digits
  · intro h
    cases h with
    | plain head value => exact .inl ⟨head,_,value,rfl,rfl⟩
    | negative minus value => exact .inr ⟨minus,_,value,rfl,rfl⟩

theorem Signed.syntax (h : Signed s n t) (forms : Supplies g domainShapes) :
    Syntax g (ref "signed-integer") s t := by
  apply Syntax.grant (r := signShape) (ok := forms _ _ (by simp [domainShapes]))
  cases h with
  | plain _ value => exact Syntax.absent.seq (Syntax.lexical ((Grammar.Lexical.integer_iff _).mpr ⟨_,value⟩))
  | negative minus value =>
    exact (Syntax.literal minus).present.seq (Syntax.lexical ((Grammar.Lexical.integer_iff _).mpr ⟨_,value⟩))

theorem Signed.span (h : Signed s n t) : Span s t := by
  cases h with
  | plain => exact .advance
  | negative => exact Span.advance.trans .advance

/-- An ordered interval fits a 64-bit carrier. -/
def Fits (lo hi : Int) := lo ≤ hi ∧ ((-(2^63) ≤ lo ∧ hi < 2^63) ∨ (0 ≤ lo ∧ hi < 2^64))

inductive Domain (s : Cursor) : DeclValue → Cursor → Prop
  | bounds (eq : (token s).text = "=") (low : Signed (advance s) lo mid)
      (range_ : (token mid).text = "..") (high : Signed (advance mid) hi last)
      (semi : (token last).text = ";") (fits : Fits lo hi) :
      Domain s (.domain lo hi) (advance last)

theorem domain_iff : Reads (parseDomain name) s d t ↔ Domain s d t := by
  simp only [parseDomain, reads_bind, reads_expect, signed_iff, reads_ite, reads_error,
    reads_pure, and_assoc, exists_and_left, exists_eq_left']
  simp
  constructor
  · rintro ⟨eq,lo,mid,low,dots,hi,last,high,semi,ordered,carrier,rfl,rfl⟩
    exact .bounds eq low dots high semi (by unfold Fits; omega)
  · intro h
    cases h with
    | bounds eq lo range_ hi semi fits =>
      unfold Fits at fits
      exact ⟨eq,_,_,lo,range_,_,_,hi,semi,by omega,by omega,rfl,rfl⟩

theorem Domain.span (d : Domain s value t) : Span s t := by
  cases d with
  | bounds _ lo _ hi =>
    exact (((Span.advance.trans lo.span).trans .advance).trans hi.span).trans .advance

theorem Domain.syntax (h : Domain (advance (advance s)) d t) (forms : Supplies g domainShapes)
    (keyword : (token s).text = "domain") (name : Vive.Surface.validName (token (advance s)).text) :
    Syntax g (ref "domain-decl") s t := by
  cases h with
  | bounds eq lo dots hi semi =>
    have fields : Syntax g boundsShape (advance (advance s)) _ :=
      (Syntax.literal eq).seq ((lo.syntax forms).seq ((Syntax.literal dots).seq
        ((hi.syntax forms).seq (Syntax.literal semi))))
    exact ((Syntax.literal keyword).seq ((Syntax.ident name).seq fields)).grant
      (forms "domain-decl" domainShape (by simp [domainShapes]))

end ViveProofs.Parser.Declarations
