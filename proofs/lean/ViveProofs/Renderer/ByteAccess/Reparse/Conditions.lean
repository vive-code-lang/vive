-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.ByteAccess.Reparse.Assignment
import ViveProofs.Renderer.ByteAccess.Parsing.Meaning

/-! The optional address and value checks reparse at the C
    comparison, disjunction and conjunction precedence levels. -/
namespace ViveProofs.Renderer.ByteAccess.Reparse
open Vive.C.Scalar (Token Tokens Expr Place)
open Renderer.Operands (Valid ObjectCode WordCode)

open Vive.C.Views (Transfer)
open Renderer.Operands (Phrase)
open Parsing (mode Conditions Extent small)

def guards (check : Transfer.Checks) := need (mode check.bounds) ++ byte (!check.size)

def testText (a : Names) (check : Transfer.Checks) :=
  String.intercalate " && " ((guards check).map (Test.code a))

def FlagName : Transfer.Bounds → Prop
  | .preflight name_ => Valid name_
  | _ => True

structure WellFormed (op : Transfer.Operands) (check : Transfer.Checks) : Prop where
  flag : FlagName check.bounds
  width : check.size → ∃ v, op.action = .store v

private theorem Spelled.address (code : Spelled a op) : Phrase 8 (Test.byteRoom.code a) op.room := by
  obtain ⟨_,idx⟩ := code.index
  obtain ⟨_,view⟩ := code.view
  have len := (view.field Operands.len).simple
  have check := (idx.simple.power 9).binary (len.power 9) "<" (Lexer.tokenize_iff.mp rfl)
    (power := 8) (f := Expr.binary .lt) rfl (by decide) (by decide)
  simpa [Test.code,Transfer.Operands.room,String.append_assoc] using check

private theorem Spelled.size (code : Spelled a op) (writes : op.action = .store value) :
    Phrase 8 (Test.byteFits.code a) (small value) := by
  have assignment := code.action
  rw [writes] at assignment
  obtain ⟨_,word⟩ := assignment
  have check := (word.simple.power 9).binary (Operands.byte_max.power 9) "<=" (Lexer.tokenize_iff.mp rfl)
    (power := 8) (f := Expr.binary .le) rfl (by decide) (by decide)
  simpa [Test.code,small,String.append_assoc] using check

private theorem Spelled.extent (h : Spelled a op) (flag : FlagName b) (active : b ≠ .omitted) :
    ∃ guard_ expr, need (mode b) = [guard_] ∧
      Extent op expr b ∧ Phrase 8 (Test.code a guard_) expr := by
  cases b with
  | omitted => contradiction
  | checked => exact ⟨_,_,rfl,.checked,h.address⟩
  | preflight s =>
    have value := (ObjectCode.name (show Valid s from flag)).simple.power 8
    have either := value.binary h.address "||" (Lexer.tokenize_iff.mp rfl) (power := 2) (f := Expr.orElse)
      rfl (by decide) (by decide)
    refine ⟨_,_,rfl,.conditional s,?_⟩
    simpa [Test.code,Transfer.Operands.room,String.append_assoc] using (either.group (by decide)).power 8

inductive Guard (a : Names) (op : Transfer.Operands) (c : Transfer.Checks) : Prop where
  | omitted (empty : guards c = []) (ok : Conditions op none c)
  | checked (live : guards c ≠ []) (ok : Conditions op (some expr) c)
      (power : n ≥ 1) (text : Phrase n (testText a c) expr)

theorem Spelled.guard (h : Spelled a op) (formed : WellFormed op c) : Guard a op c := by
  obtain ⟨b,size_⟩ := c
  by_cases room : b = .omitted
  · subst b
    cases size_
    · exact .omitted rfl .absent
    obtain ⟨v,write⟩ := formed.width rfl
    exact .checked (by simp [guards,byte,mode,need]) (.width write) (n := 8) (by decide) (h.size write)
  obtain ⟨test,expr,one,mode_,shown⟩ := h.extent formed.flag room
  change need (mode b) = [test] at one
  cases size_
  · refine .checked (by simp [guards,one]) (.room mode_) (n := 8) (by decide) ?_
    simpa [testText,guards,byte,one,String.intercalate,String.intercalate.go] using shown
  · obtain ⟨v,write⟩ := formed.width rfl
    have pair := shown.binary (h.size write) "&&" (Lexer.tokenize_iff.mp rfl) (power := 3) (f := Expr.andAlso)
      rfl (by decide) (by decide)
    refine .checked (by simp [guards,one]) (.both mode_ write) (n := 3) (by decide) ?_
    simpa [testText,guards,byte,one,String.intercalate,String.intercalate.go,String.append_assoc] using pair

end ViveProofs.Renderer.ByteAccess.Reparse
