-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Headers
import Vive.Surface.Types
import ViveProofs.Surface.Intrinsic
import ViveProofs.Parser.Syntax

/-! S0 domains denote a closed interval of the chosen signed or unsigned
word. Give both endpoints, a single value or a full integer interval. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Token Cursor DeclValue number)
open Vive.Surface.Parser (signedNumber parseDomain)
open Vive.Surface.Intrinsic (integer?)
open Vive.Core (IntDomain IntRep)
open Grammar.Lexer (Digit Numeral)
open Grammar (Rule Rules Supplies)
open Grammar.Lexical (Integer)
open Grammar.Rule (literal ref)
local infixr:60 " ⋅ " => Rule.seq

private def signShape := Rule.optional (literal "-") ⋅ Rule.token "INT"
private def intervalShape := ref "signed-integer" ⋅ Rule.optional (literal ".." ⋅ ref "signed-integer")
private def namedShape := Rule.alt (literal "word") (ref "integer-type")
private def boundsShape := literal "=" ⋅ Rule.alt intervalShape namedShape ⋅ literal ";"
private def domainShape := literal "domain" ⋅ Rule.token "IDENT" ⋅ boundsShape

private def integerShapes : Rules :=
  ViveProofs.Surface.Intrinsic.widths.map fun name => ("integer-type", literal name)

def domainShapes : Rules := ("signed-integer", signShape) :: ("domain-decl", domainShape) :: integerShapes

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

inductive NamedBounds : String → IntDomain → Prop
  | word : NamedBounds "word" .word
  | fixed (r : IntRep) : NamedBounds r.spelling (.full r)

private theorem named_iff : integer? name = some d ↔ NamedBounds name d := by
  rw [ViveProofs.Surface.Intrinsic.integer_interval]
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨r,rfl,rfl⟩)
    · exact .word
    · exact .fixed r
  · intro h
    cases h with
    | word => exact .inl ⟨rfl,rfl⟩
    | fixed r => exact .inr ⟨r,rfl,rfl⟩

open Vive.Surface (TypeEnv)

private theorem unoccupied {e : TypeEnv} (free : e.declared n = false) : e.domains[n]? = none := by
  simp [TypeEnv.declared,Std.HashMap.contains_eq_isSome_getElem?] at free
  exact Std.HashMap.getElem?_eq_none free.1.1.1

theorem fixed_domain (e : TypeEnv) (r : IntRep) (free : e.declared r.spelling = false) :
    e.asType r.spelling = .named r.spelling ∧
      e.domain (.named r.spelling) = some ⟨r.lower,r.upper⟩ := by
  have hit := ViveProofs.Surface.Intrinsic.width_lookup r free
  simp [TypeEnv.asType,TypeEnv.domain,unoccupied free,hit,Vive.Surface.Intrinsic.Binding.type,IntDomain.full]

theorem word_domain (e : TypeEnv) (free : e.declared "word" = false) :
    e.asType "word" = .named (if e.declared "Word" then "word" else "Word") ∧
    e.domain (e.asType "word") = some ⟨0,2^64-1⟩ := by
  have lo : IntDomain.word.lo = 0 := rfl
  have hi : IntDomain.word.hi = 2^64-1 := rfl
  cases upper : e.declared "Word" <;>
    simp [TypeEnv.asType,TypeEnv.domain,unoccupied,upper,free,Vive.Surface.Intrinsic.lookup?,
      Vive.Surface.Intrinsic.boolean,Vive.Surface.Intrinsic.view?,Vive.Surface.Intrinsic.integer?,Vive.Surface.Intrinsic.Binding.type,lo,hi]

/-- A width after `domain Name =` and the same unshadowed value type
    denote the same interval. The declared domain keeps its own name. -/
theorem NamedBounds.resolves (h : NamedBounds name d) (e : TypeEnv) (free : e.declared name = false) :
    e.domain (e.asType name) = some ⟨d.lo,d.hi⟩ := by
  cases h with
  | word => exact (word_domain e free).2
  | fixed r =>
    obtain ⟨name,bounds⟩ := fixed_domain e r free
    rw [name]
    exact bounds

private theorem numeral_start (h : Numeral chars) : Digit false (chars.headD ' ') := by
  cases h with
  | hex => exact (by decide : Digit false '0')
  | decimal d =>
    cases chars with
    | nil => contradiction
    | cons => exact d.1

private theorem NamedBounds.not_numeric (h : NamedBounds text d) :
    ¬Digit false (text.toList.headD ' ') ∧ text ≠ "-" := by
  cases h with
  | word => decide +kernel
  | fixed r =>
    rcases r with ⟨s,w⟩
    cases s <;> cases w <;> decide +kernel

private theorem Signed.explicit (h : Signed s n t) : integer? (token s).text = none := by
  cases lookup : integer? (token s).text with
  | none => rfl
  | some bounds =>
    obtain ⟨nonDigit,notSign⟩ := (named_iff.mp lookup).not_numeric
    cases h with
    | negative minus => contradiction
    | plain _ digits =>
      have numeral := (Grammar.Lexer.numeral_iff _).mpr ⟨_,digits⟩
      exact (nonDigit (numeral_start numeral)).elim

private theorem NamedBounds.syntax (h : NamedBounds (token s).text d) (forms : Supplies g domainShapes) :
    Syntax g namedShape s (advance s) := by
  generalize tokenName : (token s).text = name at h
  cases h with
  | word => exact (Syntax.literal tokenName).left
  | fixed r =>
    have included : ("integer-type",literal r.spelling) ∈ integerShapes := by
      exact List.mem_map.mpr ⟨r.spelling,ViveProofs.Surface.Intrinsic.spelling_width r,rfl⟩
    exact ((Syntax.literal tokenName).grant (forms _ _ (by simp [domainShapes,included]))).right

inductive Domain (s : Cursor) : DeclValue → Cursor → Prop
  | bounds (eq : (token s).text = "=") (low : Signed (advance s) lo mid)
      (range_ : (token mid).text = "..") (high : Signed (advance mid) hi last)
      (semi : (token last).text = ";") (fits : Fits lo hi) :
      Domain s (.domain lo hi) (advance last)
  | single (eq : (token s).text = "=") (low : Signed (advance s) n last)
      (semi : (token last).text = ";") (fits : Fits n n) :
      Domain s (.domain n n) (advance last)
  | named (eq : (token s).text = "=") (name : NamedBounds (token (advance s)).text bounds)
      (semi : (token (advance (advance s))).text = ";") :
      Domain s (.domain bounds.lo bounds.hi) (advance (advance (advance s)))

theorem Domain.fits (h : Domain s (.domain lo hi) t) : Fits lo hi := by
  cases h with
  | bounds _ _ _ _ _ fits => exact fits
  | single _ _ _ fits => exact fits
  | named _ found =>
    generalize (token (advance s)).text = text at found
    cases found with
    | word => unfold Fits; decide +kernel
    | fixed r =>
      rcases r with ⟨sign,width⟩
      cases sign <;> cases width <;> unfold Fits <;> decide +kernel

theorem domain_iff : Reads (parseDomain name) s d t ↔ Domain s d t := by
  simp only [parseDomain, reads_bind, reads_expect, reads_peek, and_assoc, exists_and_left, exists_eq_left']
  cases lookup : integer? (token (advance s)).text with
  | some bounds =>
    simp [and_assoc]
    constructor
    · rintro ⟨eq,semi,rfl,rfl⟩
      exact .named eq (named_iff.mp lookup) semi
    · intro h
      cases h with
      | bounds _ low | single _ low => rw [low.explicit] at lookup; contradiction
      | named eq found semi =>
        rw [named_iff.mpr found] at lookup
        cases lookup
        exact ⟨eq,semi,rfl,rfl⟩
  | none =>
    simp only [reads_bind, reads_expect, signed_iff, reads_ite, reads_error,
      reads_pure, and_assoc, exists_and_left, exists_eq_left']
    simp [and_assoc, exists_and_left]
    constructor
    · rintro ⟨eq,lo,mid,low,end_ | more⟩
      · obtain ⟨_,semi,signed,unsigned,rfl,rfl⟩ := end_
        exact .single eq low semi (by unfold Fits; omega)
      · obtain ⟨dots,hi,last,high,semi,ordered,signed,unsigned,rfl,rfl⟩ := more
        exact .bounds eq low dots high semi (by unfold Fits; omega)
    · intro h
      cases h with
      | named _ found => rw [named_iff.mpr found] at lookup; contradiction
      | bounds eq lo range_ hi semi fits =>
        unfold Fits at fits
        refine ⟨eq,_,_,lo,.inr ⟨range_,_,_,hi,semi,fits.1,?_,?_,rfl,rfl⟩⟩ <;> omega
      | single eq lo semi fits =>
        unfold Fits at fits
        refine ⟨eq,_,_,lo,.inl ⟨by rw [semi]; decide,semi,?_,?_,rfl,rfl⟩⟩ <;> omega

theorem Domain.span (d : Domain s value t) : Span s t := by
  cases d with
  | bounds _ lo _ hi =>
    exact (((Span.advance.trans lo.span).trans .advance).trans hi.span).trans .advance
  | single _ lo => exact (Span.advance.trans lo.span).trans .advance
  | named => exact (Span.advance.trans .advance).trans .advance

theorem Domain.syntax (h : Domain (advance (advance s)) d t) (forms : Supplies g domainShapes)
    (keyword : (token s).text = "domain") (name : Vive.Surface.validName (token (advance s)).text) :
    Syntax g (ref "domain-decl") s t := by
  apply Syntax.grant (r := domainShape) (ok := forms _ _ (by simp [domainShapes]))
  refine (Syntax.literal keyword).seq ((Syntax.ident name).seq ?_)
  cases h with
  | bounds eq lo dots hi semi =>
    have interval := (lo.syntax forms).seq ((Syntax.literal dots).seq (hi.syntax forms)).present
    exact (Syntax.literal eq).seq (interval.left.seq (Syntax.literal semi))
  | single eq lo semi =>
    have interval : Syntax g intervalShape _ _ := (lo.syntax forms).seq Syntax.absent
    exact (Syntax.literal eq).seq (interval.left.seq (Syntax.literal semi))
  | named eq named semi =>
    exact (Syntax.literal eq).seq ((named.syntax forms).right.seq (Syntax.literal semi))

end ViveProofs.Parser.Declarations
