-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Operands.Phrase

/-! Typed C constants, casts and conditional expressions
    compose within the local declarations of a fragment. -/
namespace ViveProofs.Renderer.Operands
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

open Vive.C.Scalar (Expr CType)
open Vive.C.Scalar.Parser (Scope)

variable {scope : Scope}

theorem Infix.expression (h : Infix high ts x scope) (power : 1 ≤ high) (after : NoPostfix tail) (end_ : Stop 1 tail) :
    Vive.C.Scalar.Parser.expression scope (ts++tail) = some (x,tail) :=
  h.read power (by simp; omega) after end_

theorem Simple.name (ok : Valid id_) (free : scope.tables.lookup id_ = none) (scalar : scope.product ≠ some id_) :
    Simple id_ (.load (Vive.C.Scalar.Parser.lookup scope id_)) scope :=
  ⟨_,Lexer.name ok.name,named ok free scalar⟩

theorem Simple.number {n : Nat} (ok : n < 2^31) : Simple (toString n) (.literal .int n) scope :=
  ⟨_,Lexer.number n,numeral ok⟩

theorem Simple.zero : Simple "0" (.literal .int 0) scope := number (n := 0) (by decide)
theorem Simple.one : Simple "1" (.literal .int 1) scope := number (n := 1) (by decide)

theorem Simple.negOne : Simple "-1" (.unary .negate (.literal .int 1)) scope := by
  have sign : Lexer.Lexed "-" [.symbol "-"] := Lexer.tokenize_iff.mp rfl
  have one_ : Lexer.Lexed "1" [.number 1] := Lexer.number 1
  exact ⟨_,sign.append one_ (Lexer.symbol_before (c := '1') (by decide)),(numeral (i := 1) (by decide)).minus⟩

theorem Simple.natural (n : Nat) : Simple ("UINT64_C(" ++ toString n ++ ")") (.literal .u64 n) scope :=
  ⟨_,(WordCode.constant n).atom.lexed,(WordCode.constant n).inScope True.intro⟩

theorem Simple.negated (n : Nat) : Simple ("-INT64_C(" ++ toString n ++ ")") (.unary .negate (.literal .i64 n)) scope := by
  have start : Lexer.Lexed "-INT64_C(" [.symbol "-",.name "INT64_C",.symbol "("] := Lexer.tokenize_iff.mp rfl
  have arg := start.followed (Lexer.number n) (c := '(') rfl (by decide)
  have operand : Primary [.name "INT64_C",.symbol "(",.number n,.symbol ")"] (.literal .i64 n) scope := by
    refine ⟨by simp,?_,?_⟩
    · intro id_ eq; cases Token.name.inj (Option.some.inj eq); rfl
    intro k tail fuel bound
    cases k with
    | zero => contradiction
    | succ k => exact (signed_head n k tail).trans (fields_end bound.2)
  exact ⟨_,arg.append (show Lexer.Lexed ")" [.symbol ")"] from Lexer.tokenize_iff.mp rfl)
    (Lexer.separated _ (c := ')') (by decide)),operand.minus⟩

theorem Simple.group (h : Simple src x scope) : Simple ("(" ++ src ++ ")") x scope :=
  (h.power 1).group (by decide)

theorem Simple.convert (h : Simple src x scope) (name_ : Lexer.Lexed type_ [.name type_])
    (parse : CType.parse? type_ = some ty) : Simple ("(" ++ type_ ++ ")" ++ src) (.cast ty x) scope := by
  obtain ⟨ts,lex,term⟩ := h
  exact ⟨_,name_.group.followed lex (c := ')') rfl (by decide),term.convert parse⟩

theorem Phrase.ternary (hc : Phrase pc cond_ c scope) (hx : Phrase px yes x scope) (hy : Phrase py no y scope)
    (c_ : 1 ≤ pc) (x_ : 1 ≤ px) (y_ : 1 ≤ py) :
    Simple ("(" ++ cond_ ++ " ? " ++ yes ++ " : " ++ no ++ ")") (.cond c x y) scope := by
  obtain ⟨ts,clex,time⟩ := hc
  obtain ⟨xs,xlex,first⟩ := hx
  obtain ⟨ys,ylex,second⟩ := hy
  have left := clex.operator (op := "?") (Lexer.tokenize_iff.mp rfl) xlex
  have text := left.operator (op := ":") (Lexer.tokenize_iff.mp rfl) ylex
  have start : NoCast (ts ++ .symbol "?" :: xs ++ .symbol ":" :: ys) := by
    rw [List.append_assoc]
    exact time.start.append time.nonempty
  refine ⟨_,?_,Receives.primary (inside (by simp) start (time.choose first second c_ x_ y_)) (by simp) (nonType _)⟩
  rw [show " ? " = " " ++ "?" ++ " " from rfl,show " : " = " " ++ ":" ++ " " from rfl]
  simpa only [String.append_assoc] using text.group

theorem Phrase.composed (a : Phrase pl sa x scope) (b : Phrase pr sb y scope)
    (op : String) (power : Nat) (fn : Expr → Expr → Expr)
    (spell : Lexer.Lexed op [.symbol op] := by exact Lexer.tokenize_iff.mp rfl)
    (rule : Vive.C.Scalar.Parser.infix? op = some (power,fn) := by rfl)
    (lhs : power ≤ pl := by decide) (rhs : power < pr := by decide) :
    Phrase power (sa ++ (" " ++ op ++ " ") ++ sb) (fn x y) scope := by
  simpa only [String.append_assoc] using a.binary b op spell rule lhs rhs

theorem Simple.binary (a : Simple sa x scope) (b : Simple sb y scope)
    (op : String) (power : Nat) (fn : Expr → Expr → Expr)
    (spell : Lexer.Lexed op [.symbol op] := by exact Lexer.tokenize_iff.mp rfl)
    (rule : Vive.C.Scalar.Parser.infix? op = some (power,fn) := by rfl) :
    Phrase power (sa ++ (" " ++ op ++ " ") ++ sb) (fn x y) scope :=
  (a.power power).composed (b.power (power+1)) op power fn spell rule (by omega) (by omega)

end ViveProofs.Renderer.Operands
