-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Operands.Binary
import ViveProofs.Renderer.Operands.Parsed

/-! Composition of tokenized and parsed scalar C expressions
    at their original operator precedence. -/
namespace ViveProofs.Renderer.Operands
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

open Vive.C.Scalar (Expr)
open Vive.C.Scalar.Parser (infix? Scope)

def Simple (source : String) (x : Expr) (scope : Scope := {}) := ∃ ts, Lexer.Lexed source ts ∧ Primary ts x scope
def Phrase (power : Nat) (source : String) (x : Expr) (scope : Scope := {}) := ∃ ts, Lexer.Lexed source ts ∧ Infix power ts x scope

variable {scope : Scope}

theorem Simple.power (h : Simple source x scope) (n : Nat) : Phrase n source x scope := by
  obtain ⟨ts,a,p⟩ := h
  exact ⟨ts,a,p.power n⟩

theorem Phrase.group (h : Phrase n source x scope) (power : 1 ≤ n) : Simple ("("++source++")") x scope := by
  obtain ⟨ts,a,p⟩ := h
  exact ⟨_,a.group,p.group power⟩

theorem Phrase.binary (a : Phrase pl left x scope) (b : Phrase pr right y scope)
    (op : String) (spelling : Lexer.Lexed op [.symbol op])
    (rule : infix? op = some (power,f)) (lhs : power ≤ pl) (rhs : power < pr) :
    Phrase power (left ++ " " ++ op ++ " " ++ right) (f x y) scope := by
  obtain ⟨xs,left_,l⟩ := a
  obtain ⟨ys,right_,r⟩ := b
  exact ⟨_,left_.operator spelling right_,l.binary r rule lhs rhs⟩

theorem Phrase.complete (h : Phrase high source x) (strength : high ≥ 1) :
    Vive.C.Scalar.Parser.parseExpr source = some x := by
  obtain ⟨ts,lex,read_⟩ := h
  have parsed : Vive.C.Scalar.Parser.expression {} ts = some (x,[]) := by
    have step := read_.read (n := 2*ts.length+1) strength (by omega) (tail := [])
      (by simp [NoPostfix,Standalone,Closed]) rfl
    simpa [Vive.C.Scalar.Parser.expression] using step
  simp [Vive.C.Scalar.Parser.parseExpr,Lexer.tokenize_iff.mpr lex,parsed]

theorem ObjectCode.simple (o : ObjectCode s ts p) : Simple s (.load (.outer p)) := ⟨_,o.atom.lexed,o.primary⟩
theorem WordCode.simple (o : WordCode s ts x) : Simple s x := ⟨_,o.atom.lexed,o.primary⟩

theorem byte_max : Simple "UINT8_MAX" (.literal .int 255) := by
  refine ⟨[.name "UINT8_MAX"],Lexer.tokenize_iff.mp rfl,by simp,?_,?_⟩
  · intro id_ eq; cases Token.name.inj (Option.some.inj eq); rfl
  · intro n tail enough edge
    cases n with
    | zero => contradiction
    | succ n => exact maximum edge.1

end ViveProofs.Renderer.Operands
