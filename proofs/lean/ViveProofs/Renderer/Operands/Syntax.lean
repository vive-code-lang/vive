-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Operands.Names
import Vive.Core.Native.Instructions
import Vive.C.Scalar.Expressions

/-! The native spellings of a C lvalue or word operand, their
    token sequence and their scalar C syntax tree. -/
namespace ViveProofs.Renderer.Operands
open Vive.C.Scalar (Token Tokens)
open Vive.C.Scalar.Lexer

open Vive.Core.Native (Emitter)
open Vive.C.Scalar (Place Expr)

inductive ObjectCode : String → Tokens → Place → Prop where
  | name (ok : Valid s) : ObjectCode s [.name s] (.name s)
  | indirect (inner : ObjectCode s ts p) :
      ObjectCode ("(*" ++ s ++ ")") (.symbol "(" :: .symbol "*" :: ts ++ [.symbol ")"]) (.deref p)
  | group (inner : ObjectCode s ts p) :
      ObjectCode ("(" ++ s ++ ")") (.symbol "(" :: ts ++ [.symbol ")"]) p
  | field (base : ObjectCode s ts p) (ok : Valid leaf) :
      ObjectCode (s ++ "." ++ leaf) (ts ++ [.symbol ".",.name leaf]) (.field p leaf)

inductive WordCode : String → Tokens → Expr → Prop where
  | load (obj : ObjectCode s ts p) : WordCode s ts (.load (.outer p))
  | widen (obj : ObjectCode s ts p) :
      WordCode ("((uint64_t)" ++ s ++ ")")
        ([.symbol "(",.symbol "(",.name "uint64_t",.symbol ")"] ++ ts ++ [.symbol ")"])
        (.cast .u64 (.load (.outer p)))
  | constant (n : Nat) : WordCode ("UINT64_C(" ++ toString n ++ ")")
        [.name "UINT64_C",.symbol "(",.number n,.symbol ")"] (.literal .u64 n)

theorem ObjectCode.atom (obj : ObjectCode s ts p) : Lexer.Atom s ts := by
  induction obj with
  | name ok => exact Lexer.word ok.name
  | indirect _ ih => exact ih.indirect
  | group _ ih => exact ih.group
  | field _ leaf ih => exact ih.member leaf.name

theorem WordCode.atom (code : WordCode s ts expr) : Lexer.Atom s ts := by
  cases code with
  | load obj => exact obj.atom
  | widen obj =>
    apply Lexer.enclose (last := ")")
      (labels := [.symbol "(",.symbol "(",.name "uint64_t",.symbol ")"])
    · exact Lexer.tokenize_iff.mp rfl
    · exact obj.atom.lexed
    · rfl
    · exact ⟨'(',rfl,by decide⟩
    · exact obj.atom.start
  | constant n => exact Lexer.constant n

theorem place (e : Emitter) (i : Nat) : ∃ ts p, ObjectCode (e.place i) ts p := by
  apply Places.generated e i (P := fun s => ∃ ts p, ObjectCode s ts p)
  · intro stem member n
    exact ⟨_,_,.name (slot e (by simp at member; rcases member with rfl|rfl|rfl <;> decide) n)⟩
  · intro n
    exact ⟨_,_,.indirect (.name (slot e (by decide) n))⟩
  · rintro s ⟨ts,p,base⟩ n
    rw [show ".f" = "." ++ "f" from rfl,←String.append_assoc s "." "f",String.append_assoc (s++".")]
    exact ⟨_,_,base.field (field n)⟩
  · rintro s ⟨ts,p,base⟩
    exact ⟨_,_,.group base⟩

theorem contents {e : Emitter} (ok : e.contents slot_ = .ok view) : ∃ ts p, ObjectCode view ts p := by
  obtain ⟨ts,p,code⟩ := place e slot_
  obtain ⟨_,_,ok⟩ := Vive.Core.Result.bind_ok ok
  split at ok <;> cases Except.ok.inj ok
  · exact ⟨_,_,code.indirect⟩
  · exact ⟨_,_,code⟩

theorem arg (e : Emitter) (a : Vive.Core.Arg) : ∃ ts x, WordCode (e.arg a) ts x := by
  unfold Emitter.arg Vive.C.word
  cases a with
  | lit n =>
    change ∃ ts x, WordCode ("UINT64_C(" ++ toString n ++ ")") ts x
    exact ⟨_,_,.constant n.toNat⟩
  | reg i =>
    obtain ⟨ts,p,base⟩ := place e i
    dsimp only
    split
    · exact ⟨_,_,.widen base⟩
    · exact ⟨_,_,.load base⟩

end ViveProofs.Renderer.Operands
