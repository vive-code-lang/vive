-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Parsing.Sequence
import ViveProofs.Renderer.ByteAccess.Syntax
import ViveProofs.Renderer.Operands

/-! Tokenize and read a generated direct byte assignment and
    its final jump while preserving the enclosing worker’s suffix. -/
namespace ViveProofs.Renderer.ByteAccess.Reparse
open Vive.C.Scalar (Token Tokens Expr Place)
open Renderer.Operands (Valid ObjectCode WordCode)

open Vive.C (label)
open Vive.C.Views (Transfer)
open Parsing (Assignment)

def form : Transfer.Action → ByteIO.Form
  | .load _ => .load
  | .store _ => .store

structure Spelled (names : Names) (op : Transfer.Operands) : Prop where
  view : ∃ ts, ObjectCode names.view ts op.view
  index : ∃ ts, WordCode names.pos ts op.index
  action : match op.action with
    | .load dst => ∃ ts, ObjectCode names.dst ts dst
    | .store val => ∃ ts, WordCode names.value ts val

def labels (pc : Nat) : Tokens := [.name "goto",.name (label pc),.symbol ";"]

private theorem semicolon (h : Lexer.Lexed s ts) : Lexer.Lexed (s ++ ";") (ts ++ [.symbol ";"]) :=
  h.terminated (Lexer.tokenize_iff.mp rfl) (c := ';') (by decide) rfl

theorem control (pc : Nat) : Lexer.Lexed (jump pc) (labels pc) := by
  have key : Lexer.Lexed "goto" [.name "goto"] := Lexer.tokenize_iff.mp rfl
  exact semicolon (key.spaced (Lexer.name (Operands.label pc).name))

theorem target (pc : Nat) (rest : Tokens) : Vive.C.Scalar.Parser.jump (labels pc ++ rest) = some (label pc,rest) := by
  simp [Vive.C.Scalar.Parser.jump,labels,guard,(Operands.label pc).ok]

private def indexed (v i : Tokens) := v ++ [.symbol ".",.name "data",.symbol "["] ++ i ++ [.symbol "]"]
private def lookup (v i : String) := v ++ ".data[" ++ i ++ "]"

private theorem data (v : ObjectCode owner vs p) (i : WordCode idx ts x) :
    Lexer.Lexed (lookup owner idx) (indexed vs ts) := by
  have mark : Lexer.Lexed ".data[" [.symbol ".",.name "data",.symbol "["] := Lexer.tokenize_iff.mp rfl
  have before := v.atom.lexed.append mark v.atom.dot
  have any := before.before i.atom.lexed (p := "[") (by simp) i.atom.start
  exact any.terminated (Lexer.tokenize_iff.mp rfl) (c := ']') (by decide) rfl

private theorem assign (x : Lexer.Lexed a xs) (y : Lexer.Lexed b ys) :
    Lexer.Lexed (a ++ " = " ++ b ++ ";") (xs ++ [.symbol "="] ++ ys ++ [.symbol ";"]) := by
  have key : Lexer.Lexed "=" [.symbol "="] := Lexer.tokenize_iff.mp rfl
  simpa only [String.append_assoc,show " " ++ "=" ++ " " = " = " from rfl] using semicolon ((x.spaced key).spaced y)

private def cast8 : Tokens := [.symbol "(",.name "uint8_t",.symbol ")"]

private theorem byteCast (w : WordCode src ts x) : Lexer.Lexed ("(uint8_t)" ++ src) (cast8 ++ ts) := by
  have ty : Lexer.Lexed "(uint8_t)" cast8 := Lexer.tokenize_iff.mp rfl
  exact ty.before w.atom.lexed (p := ")") rfl w.atom.start

private theorem not_if (o : ObjectCode src ts p) (tail : Tokens) :
    (ts++tail).head? ≠ some (.name "if") := by
  induction o generalizing tail with
  | name id_ =>
    intro h
    have missing := (Operands.identifier_iff.mp id_.ok).2.1
    rw [Token.name.inj (Option.some.inj h)] at missing
    exact missing (by decide)
  | indirect | group => simp
  | field _ _ ih => rw [List.append_assoc]; exact ih _

theorem Spelled.assign (code : Spelled a op) :
    ∃ ts, Lexer.Lexed (transfer a (form op.action)) ts ∧
      ∀ tail, (ts ++ tail).head? ≠ some (.name "if") ∧ Assignment (ts++tail) op tail := by
  rcases op with ⟨owner,index,action⟩
  obtain ⟨⟨vs,v⟩,⟨is_,i⟩,data_⟩ := code
  have mem := data v i
  cases action with
  | load dst =>
    obtain ⟨ds,d⟩ := data_
    refine ⟨ds ++ [.symbol "="] ++ indexed vs is_ ++ [.symbol ";"],?_,?_⟩
    · simpa [lookup,transfer,form,String.append_assoc] using Reparse.assign d.atom.lexed mem
    intro tail
    simp only [indexed,List.append_assoc,List.cons_append,List.nil_append]
    refine ⟨not_if d _,.load (d.result ?_ rfl) (v.project Operands.data ?_ rfl) (i.primary.expression ?_ rfl)⟩
    all_goals simp [Operands.NoPostfix,Operands.Standalone,Operands.Closed]
  | store value =>
    obtain ⟨ws,w⟩ := data_
    refine ⟨indexed vs is_ ++ [.symbol "="] ++ (cast8 ++ ws) ++ [.symbol ";"],?_,?_⟩
    · simpa [lookup,transfer,form,String.append_assoc] using Reparse.assign mem (byteCast w)
    intro tail
    have number := w.primary.convert (show Vive.C.Scalar.CType.parse? "uint8_t" = some (.fixed ⟨false,.u8⟩) from rfl)
    simp only [indexed,List.append_assoc,List.cons_append,List.nil_append]
    refine ⟨not_if v _,.store (v.project Operands.data ?_ rfl) (i.primary.expression ?_ rfl) ?_⟩
    · simp [Operands.Closed]
    · simp [Operands.NoPostfix,Operands.Standalone,Operands.Closed]
    · rw [←List.append_assoc cast8]
      exact number.expression (by simp [Operands.NoPostfix,Operands.Standalone,Operands.Closed]) rfl

end ViveProofs.Renderer.ByteAccess.Reparse
