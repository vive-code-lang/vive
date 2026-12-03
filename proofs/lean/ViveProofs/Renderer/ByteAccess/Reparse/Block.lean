-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Reparse.Conditions

/-! Read the entire emitted octet transfer and its exact
    continuations in a surrounding worker token stream. -/
namespace ViveProofs.Renderer.ByteAccess.Reparse
open Vive.C.Scalar (Token Tokens Expr Place)
open Renderer.Operands (Valid ObjectCode WordCode)

open Vive.C.Views (Transfer)
open Vive.C (label)
open Parsing (Preamble Parsed)
open Renderer.Operands (Phrase)

private def start (src : String) (no : Nat) := "if (!(" ++ src ++ ")) " ++ jump no

private theorem header (inner : Phrase n src expr) (power : 1 ≤ n) (no : Nat) :
    ∃ ts, Lexer.Lexed (start src no) ts ∧ ∀ rest, Preamble (ts++rest) (some (expr,label no)) rest := by
  obtain ⟨test,atom,rule⟩ := inner
  have first : Lexer.Lexed "if (!(" [.name "if",.symbol "(",.symbol "!",.symbol "("] := Lexer.tokenize_iff.mp rfl
  have last : Lexer.Lexed "))" [.symbol ")",.symbol ")"] := Lexer.tokenize_iff.mp rfl
  have lead := first.before atom.lexed (p := "(") rfl atom.start
  have close := lead.terminated last (c := ')') (by decide) rfl
  have answer := close.spaced (control no)
  refine ⟨[.name "if",.symbol "(",.symbol "!",.symbol "("] ++ test ++ [.symbol ")",.symbol ")"] ++ labels no,?_,?_⟩
  · simpa [start,String.append_assoc] using answer
  intro rest
  have actual := (rule.group power).not.expression (Operands.closing (labels no ++ rest)) rfl
  have parsed := Preamble.present actual (target no rest)
  simpa only [List.cons_append,List.append_assoc,List.nil_append] using parsed

def expected (op : Transfer.Operands) (check : Transfer.Checks) (yes no : Nat) : Transfer :=
  ⟨op,check,label yes,if (guards check).isEmpty then none else some (label no)⟩

theorem Spelled.transfer (spell : Spelled a op) (valid : WellFormed op c) (yes no : Nat) :
    ∃ ts, Lexer.Lexed (direct a (form op.action) (guards c) yes no) ts ∧
      ∀ rest, Parsed (ts ++ rest) (expected op c yes no) rest := by
  obtain ⟨ts,text,assignment⟩ := spell.assign
  have success := text.spaced (control yes)
  cases spell.guard valid with
  | omitted empty cond_ =>
    rw [empty]
    refine ⟨_,success,fun rest => ?_⟩
    rw [List.append_assoc,expected,empty]
    obtain ⟨not_,assign⟩ := assignment (labels yes ++ rest)
    have missing : Preamble (ts ++ (labels yes ++ rest)) none (ts ++ (labels yes ++ rest)) := by
      apply Preamble.absent
      intro _ eq
      rw [eq] at not_
      exact not_ rfl
    exact .transfer missing assign (target yes rest) cond_
  | checked live cond_ power code =>
    obtain ⟨branch,leading,preamble⟩ := header code power no
    refine ⟨branch ++ (ts ++ labels yes),?_,?_⟩
    · have both := leading.spaced success
      unfold direct
      split <;> first | contradiction | exact both
    intro rest
    rw [List.append_assoc,List.append_assoc,expected,if_neg (by simpa using live)]
    exact .transfer (preamble _) (assignment _).2 (target yes rest) cond_

/-- Readback in isolation and at a position in a longer worker. -/
def Recognized (source : String) (t : Transfer) :=
  ∃ ts, Vive.C.Scalar.Lexer.tokenize source = some ts ∧ ∀ tail, Transfer.parse (ts++tail) = some (t,tail)

theorem Recognized.read (p : Recognized src t) : Transfer.read src = some t := by
  obtain ⟨ts,lex,rest⟩ := p
  exact Parsing.read_iff.mpr ⟨ts,lex,Parsing.parse_iff.mp (by simpa using rest [])⟩

theorem Spelled.recognized (spell : Spelled a op) (valid : WellFormed op c) (yes no : Nat) :
    Recognized (direct a (form op.action) (guards c) yes no) (expected op c yes no) := by
  obtain ⟨ts,lex,read_⟩ := spell.transfer valid yes no
  exact ⟨ts,Lexer.tokenize_iff.mpr lex,fun tail => Parsing.parse_iff.mpr (read_ tail)⟩

end ViveProofs.Renderer.ByteAccess.Reparse
