-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.IntegerSource.Sequence

/-! Assignments, conditional jumps and overflow builtins
    consume exactly their own source tokens in a scalar block. -/
namespace ViveProofs.Renderer.IntegerSource
open Vive.Core

open Vive.C.Scalar (CType Expr Object Action Token Tokens)
open Vive.C.Scalar.Parser (Scope branch builtin?)
open Operands (Simple Phrase NoPostfix control labels target)
open Vive.C (label)
variable {ctx : Scope}

def jump (pc : Nat) := "goto " ++ label pc ++ ";"

theorem Code.assign (a : Simple place (.load dst) ctx) (b : Phrase n src x ctx) (strong : 1 ≤ n) :
    Code ctx (place ++ " = " ++ src ++ "; ") [.assign dst x] := by
  obtain ⟨ps,lp,head_⟩ := a
  obtain ⟨ts,ls,term⟩ := b
  have text := Operands.semicolon (lp.operator (op := "=") (Lexer.tokenize_iff.mp rfl) ls)
  have step : Code ctx (place ++ " " ++ "=" ++ " " ++ src ++ ";") [.assign dst x] := by
    apply Code.single text (by rw [List.getLast?_append]; rfl)
    intro rest
    let rhs := ts ++ .symbol ";" :: rest
    have first : NoPostfix (.symbol "=" :: rhs) := by simp [NoPostfix,Operands.Standalone,Operands.Closed]
    have second : NoPostfix (.symbol ";" :: rest) := by simp [NoPostfix,Operands.Standalone,Operands.Closed]
    have got := action_assign (head_.expression first rfl) (term.expression strong second rfl)
    simpa only [List.cons_append,List.append_assoc,List.nil_append] using got
  simpa only [String.append_assoc] using step.pad

def reject (src : String) (no : Nat) := "if (" ++ src ++ ") " ++ jump no ++ " "

private theorem Code.conditional (test : Lexer.Lexed src ts)
    (read_ : ∀ rest, branch ctx (ts ++ .symbol ")" :: (labels no ++ rest)) = some (action,rest)) :
    Code ctx (reject src no) [action] := by
  have key : Lexer.Lexed "if" [.name "if"] := Lexer.tokenize_iff.mp rfl
  have issued := (key.spaced test.group).spaced (control no)
  have single_ : Code ctx ("if" ++ " " ++ ("(" ++ src ++ ")") ++ " " ++ jump no) [action] := by
    apply Code.single issued (by rw [List.getLast?_append]; rfl)
    intro tail
    simpa only [List.cons_append,List.nil_append,List.append_assoc,Vive.C.Scalar.Parser.action] using read_ tail
  simpa only [reject,String.append_assoc] using single_.pad

theorem Code.test (h : Phrase p src x ctx) (power : 1 ≤ p) (no : Nat) :
    Code ctx (reject src no) [.branch x (label no)] := by
  obtain ⟨ts,text,read_⟩ := h
  exact Code.conditional text (fun rest => branch_test (read_.expression power (Operands.closing _) rfl) (target no rest))

private theorem args (a : Lexer.Lexed sa ts) (b : Lexer.Lexed sb us) (name_ : Lexer.Lexed op [.name op]) :
    Lexer.Lexed (op ++ "(" ++ sa ++ ", " ++ sb ++ ", &value)")
      (.name op :: .symbol "(" :: ts ++ .symbol "," :: us ++ [.symbol ",",.symbol "&",.name "value",.symbol ")"]) := by
  have comma : Lexer.Lexed "," [.symbol ","] := Lexer.tokenize_iff.mp rfl
  have last : Lexer.Lexed ", &value" [.symbol ",",.symbol "&",.name "value"] := Lexer.tokenize_iff.mp rfl
  have pair := (a.append comma (Lexer.separated _ (c := ',') (by decide))).spaced b
  have all_ := (pair.append last (Lexer.separated _ (c := ',') (by decide))).group
  have answer := name_.append all_ (Lexer.separated _ (c := '(') (by decide))
  simpa only [String.append_assoc,List.append_assoc,List.cons_append,List.nil_append] using answer

theorem Code.overflow (fn : Native.Integer.Builtin) (a : Simple sa x scope) (b : Simple sb y scope) (no : Nat) :
    Code scope (reject ("__builtin_" ++ fn.name ++ "_overflow(" ++ sa ++ ", " ++ sb ++ ", &value)") no)
      [.overflow (Native.ScalarC.builtin fn) x y (.temp 0) (label no)] := by
  let op := "__builtin_" ++ fn.name ++ "_overflow"
  have id_ : builtin? op = some (Native.ScalarC.builtin fn) := by cases fn <;> rfl
  have name_ : Lexer.Lexed op [.name op] := by cases fn <;> exact Lexer.tokenize_iff.mp rfl
  obtain ⟨xs,xlex,left⟩ := a
  obtain ⟨ys,ylex,right⟩ := b
  have result : Code scope (reject (op ++ "(" ++ sa ++ ", " ++ sb ++ ", &value)") no)
      [.overflow (Native.ScalarC.builtin fn) x y (.temp 0) (label no)] := by
    apply Code.conditional (args xlex ylex name_)
    intro rest
    let suffix_ := labels no ++ rest
    let final_ := Token.symbol ")" :: .symbol ")" :: suffix_
    let out := Token.name "value" :: final_
    let second := ys ++ .symbol "," :: .symbol "&" :: out
    have comma (r : Tokens) : NoPostfix (.symbol "," :: r) := by simp [NoPostfix,Operands.Standalone,Operands.Closed]
    have local_ := (Operands.named (scope := scope) valid rfl (by simp [scope])).expression (Operands.closing (.symbol ")" :: suffix_)) rfl
    have dest : Vive.C.Scalar.Parser.object scope out = some (.temp 0,final_) := by
      unfold Vive.C.Scalar.Parser.object
      change Vive.C.Scalar.Parser.expression scope out = _ at local_
      rw [local_]
      rfl
    have step := branch_overflow id_ (left.expression (comma second) rfl)
      (right.expression (comma (.symbol "&" :: out)) rfl) dest (target no rest)
    simpa only [List.cons_append,List.nil_append,List.append_assoc] using step
  simpa only [op,String.append_assoc] using result

end ViveProofs.Renderer.IntegerSource
