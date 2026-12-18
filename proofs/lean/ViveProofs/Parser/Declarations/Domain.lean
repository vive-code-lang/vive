-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Number
import Vive.Source.Headers.Nominal
import ViveProofs.CoreSyntax.Types.Intervals.Types
import ViveProofs.CoreSyntax.Types.Rendering.Numbers
import ViveProofs.Surface.Intrinsic
import ViveProofs.Parser.Syntax

/-! The declaration reader selects a fixed integer or computes the last
    included endpoint exactly. The reader checks representability before
    the body can refer to either endpoint. -/
namespace ViveProofs.Parser.Declarations

open Vive.Surface (Token Cursor number integerLimit? NumericMember)
open Vive.Surface.Parser (signedNumber declaredInteger wholeInterval? domainWords)
open Vive.Surface.Intrinsic (integer?)
open Vive.Core (IntDomain IntRep IntType)
open Grammar.Lexer (Digit Numeral)
open Grammar (Rule Rules Supplies)
open Grammar.Lexical (Integer)
open Grammar.Rule (literal ref)
local infixr:60 " ⋅ " => Rule.seq

private def signShape := Rule.optional (literal "-") ⋅ Rule.token "INT"
private def intervalShape :=
  ref "declaration-integer" ⋅ Rule.optional (Rule.alt (literal "..") (literal "..=") ⋅ ref "declaration-integer")
private def namedShape := Rule.alt (literal "word") (ref "integer-type")
private def typedShape := namedShape ⋅ literal "(" ⋅ ref "signed-integer" ⋅ literal ")"
private def valueShape := Rule.alt (Rule.optional (literal "-") ⋅ ref "typed-integer") <| Rule.alt (ref "signed-integer")
  (namedShape ⋅ literal "." ⋅ Rule.alt (literal "min") (literal "max"))
private def boundsShape := literal "=" ⋅ Rule.alt intervalShape namedShape
private def domainShape := literal "domain" ⋅ Rule.token "IDENT" ⋅ boundsShape

private def integerShapes : Rules :=
  ViveProofs.Surface.Intrinsic.widths.map fun name => ("integer-type", literal name)

def domainShapes : Rules :=
  ("typed-integer",typedShape) :: ("signed-integer",signShape) :: ("declaration-integer",valueShape) :: ("domain-decl",domainShape) :: integerShapes

inductive Signed (s : Cursor) : Int → Cursor → Prop
  | plain (head : (token s).text ≠ "-") (value : Integer (token s).text n) :
    Signed s (Int.ofNat n) (advance s)
  | negative (minus : (token s).text = "-") (value : Integer (token (advance s)).text n) :
    Signed s (-(Int.ofNat n)) (advance (advance s))

theorem signed_iff : Reads signedNumber s n t ↔ Signed s n t := by
  simp only [signedNumber, reads_bind, reads_take, integer_read, reads_pure, and_assoc,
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

inductive NamedBounds : String → IntRep → Prop
  | word : NamedBounds "word" IntDomain.word.rep
  | fixed (r : IntRep) : NamedBounds r.spelling r

private theorem named_iff : integer? name = some d ↔ NamedBounds name d := by
  rw [ViveProofs.Surface.Intrinsic.integer_rep]
  constructor
  · rintro (⟨rfl,rfl⟩ | rfl)
    · exact .word
    · exact .fixed _
  · intro h
    cases h with
    | word => exact .inl ⟨rfl,rfl⟩
    | fixed => exact .inr rfl

private theorem numeral_start (h : Numeral chars) : Digit none (chars.headD ' ') := by
  cases h with
  | prefixed => exact (by decide : Digit none '0')
  | decimal d =>
    cases chars with
    | nil => contradiction
    | cons => exact d.1

private theorem NamedBounds.not_numeric (h : NamedBounds text r) :
    ¬Digit none (text.toList.headD ' ') ∧ text ≠ "-" := by
  cases h with
  | word => decide +kernel
  | fixed =>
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

private theorem NamedBounds.syntax (h : NamedBounds (token s).text r) (forms : Supplies g domainShapes) :
    Syntax g namedShape s (advance s) := by
  generalize tokenName : (token s).text = name at h
  cases h with
  | word => exact (Syntax.literal tokenName).left
  | fixed =>
    have included : ("integer-type",literal r.spelling) ∈ integerShapes := by
      exact List.mem_map.mpr ⟨r.spelling,ViveProofs.Surface.Intrinsic.spelling_width r,rfl⟩
    exact ((Syntax.literal tokenName).grant (forms _ _ (by simp [domainShapes,included]))).right

def IntegerLimit (d : IntRep) (key : String) (n : Int) :=
  (key = "min" ∧ n = d.lower) ∨ (key = "max" ∧ n = d.upper)

theorem integerLimit_iff : integerLimit? d name = some n ↔ IntegerLimit d name n := by
  unfold integerLimit? NumericMember.named?
  split <;> simp_all [NumericMember.bound?,IntegerLimit,eq_comm]

inductive DeclaredInteger (s : Cursor) : Int → Cursor → Prop
  | literal (value : Signed s n t) : DeclaredInteger s n t
  | typed (name : NamedBounds (token s).text d) (left : (token (advance s)).text = "(")
      (value : Signed (advance (advance s)) n u) (right : (token u).text = ")")
      (fit : d.lower ≤ n ∧ n ≤ d.upper) : DeclaredInteger s n (advance u)
  | negated (minus : (token s).text = "-") (name : NamedBounds (token (advance s)).text d)
      (left : (token (advance (advance s))).text = "(")
      (value : Signed (advance (advance (advance s))) n u) (right : (token u).text = ")")
      (fit : d.lower ≤ n ∧ n ≤ d.upper) : DeclaredInteger s (-n) (advance u)
  | limit (name : NamedBounds (token s).text d) (dot : (token (advance s)).text = ".")
      (value : IntegerLimit d (token (advance (advance s))).text n) :
      DeclaredInteger s n (advance (advance (advance s)))

theorem declared_iff : Reads declaredInteger s n t ↔ DeclaredInteger s n t := by
  by_cases neg : (token s).text = "-"
  · simp [declaredInteger,accept_bind,neg,and_assoc,exists_and_left]
    cases hit : integer? (token (advance s)).text with
    | none =>
      simp [neg,hit,integer_read,and_assoc,exists_and_left]
      constructor
      · rintro ⟨v,num,rfl,rfl⟩
        exact .literal (.negative neg num)
      · intro h
        cases h with
        | literal number => cases number <;> first | contradiction | exact ⟨_,by assumption,rfl,rfl⟩
        | typed name | limit name => exact (name.not_numeric.2 neg).elim
        | negated _ name => rw [named_iff.mpr name] at hit; contradiction
    | some d =>
      simp [neg,hit,accept_bind,signed_iff,reads_ite,IntDomain.full,IntDomain.contains,and_assoc,exists_and_left]
      constructor
      · rintro ⟨left,v,u,num,close,lo,hi,rfl,rfl⟩
        exact .negated neg (named_iff.mp hit) left num close ⟨lo,hi⟩
      · intro h
        cases h with
        | literal number =>
          cases number with
          | plain head => contradiction
          | negative _ v =>
            have numeral := (Grammar.Lexer.numeral_iff _).mpr ⟨_,v⟩
            exact ((named_iff.mp hit).not_numeric.1 (numeral_start numeral)).elim
        | typed name | limit name => exact (name.not_numeric.2 neg).elim
        | negated _ name left number right fit =>
          cases Option.some.inj (hit.symm.trans (named_iff.mpr name))
          exact ⟨left,_,_,number,right,fit.1,fit.2,rfl,rfl⟩
  simp [declaredInteger,accept_bind,neg,and_assoc,exists_and_left]
  cases hit : integer? (token s).text with
  | none =>
    simp [neg,hit,integer_read,and_assoc,exists_and_left]
    constructor
    · rintro ⟨v,num,rfl,rfl⟩
      exact .literal (.plain neg num)
    · intro h
      cases h with
      | literal number => cases number <;> first | contradiction | exact ⟨_,by assumption,rfl,rfl⟩
      | typed name | limit name => rw [named_iff.mpr name] at hit; contradiction
      | negated minus => contradiction
  | some d =>
    by_cases left : (token (advance s)).text = "("
    · simp [neg,hit,accept_bind,left,signed_iff,reads_ite,IntDomain.full,IntDomain.contains,and_assoc,exists_and_left]
      constructor
      · rintro ⟨v,u,num,close,lo,hi,rfl,rfl⟩
        exact .typed (named_iff.mp hit) left num close ⟨lo,hi⟩
      · intro h
        cases h with
        | negated minus => contradiction
        | literal number => rw [number.explicit] at hit; contradiction
        | limit _ dot => simp [left] at dot
        | typed name _ number right fit =>
          cases Option.some.inj (hit.symm.trans (named_iff.mpr name))
          exact ⟨_,_,number,right,fit.1,fit.2,rfl,rfl⟩
    simp [neg,hit,accept_bind,left,and_assoc,exists_and_left]
    cases v : integerLimit? d (token (advance (advance s))).text with
    | none =>
      simp only [reads_syntaxError,and_false,false_iff]
      intro h
      cases h with
      | typed _ left => contradiction
      | negated minus => contradiction
      | literal number => rw [number.explicit] at hit; contradiction
      | limit name _ value =>
        cases Option.some.inj (hit.symm.trans (named_iff.mpr name))
        rw [integerLimit_iff.mpr value] at v
        contradiction
    | some r =>
      simp only [reads_pure]
      constructor
      · rintro ⟨dot,rfl,rfl⟩
        exact .limit (named_iff.mp hit) dot (integerLimit_iff.mp v)
      · intro h
        cases h with
        | typed _ left => contradiction
        | negated minus => contradiction
        | literal number => rw [number.explicit] at hit; contradiction
        | limit name dot value =>
          cases Option.some.inj (hit.symm.trans (named_iff.mpr name))
          exact ⟨dot,Option.some.inj (v.symm.trans (integerLimit_iff.mpr value)),rfl⟩

private theorem whole_iff :
    wholeInterval? (token s) (token s 1) = some d ↔
      (token (advance s)).text ∉ [".","("] ∧ NamedBounds (token s).text d := by
  change wholeInterval? (token s) (token (advance s)) = _ ↔ _
  simp [wholeInterval?,named_iff]

private theorem DeclaredInteger.explicit (h : DeclaredInteger s n t) :
    wholeInterval? (token s) (token s 1) = none := by
  change wholeInterval? (token s) (token (advance s)) = _
  cases h with
  | literal number => simp [wholeInterval?,number.explicit]
  | limit _ dot => simp [wholeInterval?,dot]
  | typed _ left => simp [wholeInterval?,left]
  | negated minus => simp [wholeInterval?,minus,show integer? "-" = none by decide +kernel]

theorem DeclaredInteger.span (h : DeclaredInteger s n t) : Span s t := by
  cases h with
  | literal number => exact number.span
  | limit => exact (Span.advance.trans .advance).trans .advance
  | typed _ _ value => exact ((Span.advance.trans .advance).trans value.span).trans .advance
  | negated _ _ _ value => exact (((Span.advance.trans .advance).trans .advance).trans value.span).trans .advance

private theorem DeclaredInteger.syntax (h : DeclaredInteger s n t) (forms : Supplies g domainShapes) :
    Syntax g (ref "declaration-integer") s t := by
  apply Syntax.grant (r := valueShape) (ok := forms _ _ (by simp [domainShapes]))
  cases h with
  | typed name left value right =>
    have body := (name.syntax forms).seq ((Syntax.literal left).seq ((value.syntax forms).seq (Syntax.literal right)))
    exact (Syntax.absent.seq (body.grant (forms "typed-integer" typedShape (by simp [domainShapes])))).left
  | negated minus name left value right =>
    have body := (name.syntax forms).seq ((Syntax.literal left).seq ((value.syntax forms).seq (Syntax.literal right)))
    exact ((Syntax.literal minus).present.seq (body.grant (forms "typed-integer" typedShape (by simp [domainShapes])))).left
  | literal number => exact (number.syntax forms).left.right
  | limit name dot end_ =>
    refine ((name.syntax forms).seq ((Syntax.literal dot).seq ?_)).right.right
    rcases end_ with ⟨key,_⟩ | ⟨key,_⟩
    · exact (Syntax.literal key).left
    · exact (Syntax.literal key).right

private abbrev upperEnd (dots : Cursor) (bound : Int) :=
  if (token dots).text = ".." then bound - 1 else bound

inductive DomainSpec (s : Cursor) (name : String) : List String → IntType → Cursor → Prop
  | integer (fixed : NamedBounds (token s).text rep) (next : (token (advance s)).text ∉ [".","("]) :
      DomainSpec s name [rep.spelling] (.fixed name rep) (advance s)
  | single (value : DeclaredInteger s n t) (end_ : (token t).text ≠ ".." ∧ (token t).text ≠ "..=") :
      DomainSpec s name [toString n,"..=",toString n] (.interval name n n) t
  | interval (low : DeclaredInteger s lo u) (dots : (token u).text = ".." ∨ (token u).text = "..=")
      (high : DeclaredInteger (advance u) hi t) :
      DomainSpec s name [toString lo,"..=",toString (upperEnd u hi)] (.interval name lo (upperEnd u hi)) t

private theorem bounded_iff (n : String) (lo hi : Int) (ty : IntType) :
    IntType.bounded n lo hi = .ok ty ↔
      Arithmetic.Representable (IntType.interval n lo hi).storage ∧ ty = .interval n lo hi := by
  simp only [IntType.bounded,Arithmetic.Representable,IntType.storage,
    Bool.and_eq_true,decide_eq_true_eq]
  split
  · constructor
    · intro bad; cases bad
    · rintro ⟨⟨_,ordered,_⟩,_⟩; omega
  · split
    · rename_i fits
      constructor
      · intro ok; cases ok; exact ⟨⟨fits.1,by omega,fits.2⟩,rfl⟩
      · rintro ⟨_,rfl⟩; rfl
    · rename_i bad
      constructor
      · intro ok; cases ok
      · rintro ⟨⟨low,_,high⟩,_⟩; exact (bad ⟨low,high⟩).elim

private theorem intervalWords_iff :
    Reads (Vive.Surface.Parser.intervalWords name lo hi) s words t ↔
      Arithmetic.Representable (IntType.interval name.text lo hi).storage ∧
      words = ["domain",name.text,"=",toString lo,"..=",toString hi] ∧ s = t := by
  unfold Vive.Surface.Parser.intervalWords
  cases check_ : IntType.bounded name.text lo hi with
  | error why =>
    have invalid : ¬Arithmetic.Representable (IntType.interval name.text lo hi).storage := by
      intro valid
      have ok := (bounded_iff name.text lo hi _).mpr ⟨valid,rfl⟩
      rw [check_] at ok
      contradiction
    simp [invalid]
  | ok ty =>
    have valid := ((bounded_iff _ _ _ _).mp check_).1
    simp [valid,eq_comm]

def Domain (s : Cursor) (words : List String) (t : Cursor) :=
  (token s).text = "domain" ∧ Vive.Surface.validName (token (advance s)).text ∧
  (token (advance (advance s))).text = "=" ∧
  ∃ spec ty, DomainSpec (advance (advance (advance s))) (token (advance s)).text spec ty t ∧
    Arithmetic.Representable ty.storage ∧ words = "domain" :: (token (advance s)).text :: "=" :: spec

theorem domain_iff : Reads domainWords s words t ↔ Domain s words t := by
  unfold domainWords Domain
  simp only [reads_bind,reads_expect,reads_declaredName,reads_peek,reads_peekAt,and_assoc,exists_and_left,exists_eq_left']
  generalize advance (advance (advance s)) = u
  cases lookup : wholeInterval? (token u) (token u 1) with
  | some rep =>
    simp [and_assoc]
    intro _ _ _
    constructor
    · rintro ⟨rfl,rfl⟩
      obtain ⟨next,fixed⟩ := whole_iff.mp lookup
      exact ⟨_,_,.integer fixed next,CoreSyntax.Types.Intervals.full _,rfl⟩
    · rintro ⟨_,_,spec,valid,rfl⟩
      cases spec with
      | integer fixed next =>
        cases Option.some.inj (lookup.symm.trans (whole_iff.mpr ⟨next,fixed⟩))
        exact ⟨rfl,rfl⟩
      | single low | interval low => rw [low.explicit] at lookup; contradiction
  | none =>
    simp [reads_ite,declared_iff,intervalWords_iff,and_assoc,exists_and_left]
    intro _ _ _
    constructor
    · rintro ⟨lo,mid,low,more | single⟩
      · obtain ⟨dots,hi,_,high,valid,rfl,rfl⟩ := more
        exact ⟨_,_,.interval low dots high,valid,rfl⟩
      · obtain ⟨open_,closed,valid,rfl,rfl⟩ := single
        exact ⟨_,_,.single low ⟨open_,closed⟩,valid,rfl⟩
    · rintro ⟨_,_,spec,valid,rfl⟩
      cases spec with
      | integer fixed next => rw [whole_iff.mpr ⟨next,fixed⟩] at lookup; contradiction
      | single low end_ => exact ⟨_,_,low,.inr ⟨end_.1,end_.2,valid,rfl,rfl⟩⟩
      | interval low dots high => exact ⟨_,_,low,.inl ⟨dots,_,_,high,valid,rfl,rfl⟩⟩

theorem Domain.syntax (h : Domain s words t) (forms : Supplies g domainShapes) :
    Syntax g (ref "domain-decl") s t := by
  obtain ⟨kw,id,eq,_,_,spec,_⟩ := h
  apply Syntax.grant (r := domainShape) (ok := forms _ _ (by simp [domainShapes]))
  refine (Syntax.literal kw).seq ((Syntax.ident id).seq ((Syntax.literal eq).seq ?_))
  cases spec with
  | integer fixed => exact (fixed.syntax forms).right
  | single low => exact ((low.syntax forms).seq Syntax.absent).left
  | interval low dots high =>
    rcases dots with open_ | closed
    · exact ((low.syntax forms).seq ((Syntax.literal open_).left.seq (high.syntax forms)).present).left
    · exact ((low.syntax forms).seq ((Syntax.literal closed).right.seq (high.syntax forms)).present).left

theorem declared_fixed (n : String) (r : IntRep) :
    IntType.declared n [r.spelling] = .ok (.fixed n r) := by
  have known := (Arithmetic.intRep_name_iff r.spelling r).mpr rfl
  simp [IntType.declared,known]; rfl

theorem declared_interval (n : String) (lo hi : Int) (ty : IntType) :
    IntType.declared n [toString lo,"..=",toString hi] = .ok ty ↔
      Arithmetic.Representable (IntType.interval n lo hi).storage ∧ ty = .interval n lo hi := by
  have exactValue (x : Int) := Text.decimalInt_iff.mpr (CoreSyntax.Types.Rendering.signed_rendered x)
  simpa only [IntType.declared,exactValue,pure_bind] using bounded_iff n lo hi ty

/-- Every successful read keeps the declared name and the exact selected
    representation or bounds. Only representable intervals reach the slot. -/
theorem DomainSpec.declared (h : DomainSpec s name spec ty t) :
    IntType.declared name spec = .ok r ↔ Arithmetic.Representable ty.storage ∧ r = ty := by
  cases h with
  | integer fixed =>
    rename_i rep _
    have fits : Arithmetic.Representable (IntType.fixed name rep).storage :=
      CoreSyntax.Types.Intervals.full rep
    simp only [declared_fixed, Except.ok.injEq, fits, true_and, eq_comm]
  | single | interval => exact declared_interval ..

theorem DomainSpec.alias (h : DomainSpec s name spec ty t) :
    Vive.Core.parseAlias loc ("domain" :: name :: "=" :: spec) = .ok a ↔
      CoreSyntax.Header.Symbol name ∧ !Vive.Core.reservedTypeName name ∧
      Arithmetic.Representable ty.storage ∧ a = ⟨name,[],.concrete (.integer ty),loc⟩ := by
  unfold Vive.Core.parseAlias
  simp only [except_bind_ok_iff,CoreSyntax.Header.declaration_iff,and_assoc,exists_and_left,exists_eq_left]
  by_cases reserved : Vive.Core.reservedTypeName name
  · simp [reserved,bind,Except.bind]
  simp [except_bind_ok_iff,reserved,h.declared,pure,Except.pure,and_assoc,exists_and_left]
  exact fun _ _ => eq_comm

def Normalized (h : Vive.Source.Line) (words : List String) (d : Vive.Source.Declaration) :=
  let path := h.file.getD "<source>"
  ∃ tokens cooked t,
    Vive.Surface.lex path (" ".intercalate words) h.number = .ok tokens ∧
    Domain {path,tokens} cooked t ∧ (token t).text = "<eof>" ∧
    d = {header := {h with content := .text cooked}}

theorem normalization_iff (h : Vive.Source.Line) (match_ : Vive.Source.recordModifiers source = (a,b,"domain" :: n :: rest)) :
    Vive.Source.Headers.completeHeader h source = .ok d ↔ Normalized h source d := by
  unfold Vive.Source.Headers.completeHeader
  simp only [match_,beq_self_eq_true,↓reduceIte]
  unfold Normalized
  constructor
  · intro read
    obtain ⟨tokens,lexed,read⟩ := Vive.Core.Result.bind_ok read
    obtain ⟨⟨words,t⟩,parsed,read⟩ := Vive.Core.Result.bind_ok read
    simp [finish_iff,seqLeft_eq_bind,domain_iff,and_assoc,exists_and_left] at parsed
    obtain ⟨_,stop,spec,eof,rfl,rfl⟩ := parsed
    exact ⟨tokens,_,stop,lexed,spec,eof,(Except.ok.inj read).symm⟩
  · rintro ⟨tokens,cooked,t,lexed,read,eof,rfl⟩
    have parsed : Vive.Surface.Pass.finish (domainWords <* Vive.Surface.expect "<eof>")
        {path := h.file.getD "<source>",tokens} = .ok (cooked,advance t) := by
      simp [finish_iff,seqLeft_eq_bind,domain_iff,and_assoc,exists_and_left]
      exact ⟨cooked,t,read,eof,rfl,rfl⟩
    rw [lexed]
    simp only [bind,Except.bind,parsed]
    rfl

end ViveProofs.Parser.Declarations
