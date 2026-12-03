-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.SystemOp.Dispatch

/-! Declarative operand and type requirements of each listed System
    operation. Resolution assigns physical indices and literal values.
    Move requires distinct locations and a transferable source type. -/
namespace ViveProofs.CoreSyntax.SystemOp
open Vive.Core
open Check (OperandScope resolveOp)

def Transfer (s : OperandScope) (i j : Nat) :=
  i ≠ j ∧ (s.slot i).ty.isBorrowed = false ∧ (s.slot j).ty = (s.slot i).ty

private theorem transfer_iff : transfer s i j = .ok out ↔ Transfer s i j ∧ out = Op.move i j := by
  unfold transfer Transfer
  by_cases eq : i = j <;> cases ty : (s.slot i).ty.isBorrowed <;>
    simp [eq,ty,Header.bind_iff,pure,Except.pure,throw]
  constructor
  · rintro ⟨⟨⟨⟩,t⟩,rfl⟩; exact ⟨expected.mp t,rfl⟩
  · rintro ⟨h,rfl⟩; exact ⟨⟨(),expected.mpr h⟩,rfl⟩

def Meaning (s : OperandScope) (cmd : Command) (out : Op) : Prop :=
  let dst := fun name => Typed s name .word
  let own := fun name => Typed s name .owner
  let w := Word s
  let bank := Index (names s.decl)
  let val := Argument (names s.decl)
  match cmd with
  | .set d x => ∃ i a, dst d i ∧ w x a ∧ out = Op.set i a
  | .ctz d x => ∃ i a, dst d i ∧ w x a ∧ out = Op.countZeros .low i a
  | .alloc d x => ∃ i a, own d i ∧ w x a ∧ out = Op.alloc i a
  | .grow d x => ∃ i a, own d i ∧ w x a ∧ out = Op.reserve i a
  | .binary f d x y => ∃ i a b, dst d i ∧ w x a ∧ w y b ∧ out = Op.bin f.value i a b
  | .cmp f x y => ∃ a b, w x a ∧ w y b ∧ out = Op.cmp f.value a b
  | .load d src x => ∃ i j a, dst d i ∧ own src j ∧ w x a ∧ out = Op.load i j a
  | .store d x y => ∃ i a b, own d i ∧ w x a ∧ w y b ∧ out = Op.store i a b
  | .copy d x src y n => ∃ i a j b len, bank d i ∧ val x a ∧ bank src j ∧ val y b ∧ val n len ∧ out = Op.bank (.copy i a j b len)
  | .move x y => ∃ i j, Place s x i ∧ Place s y j ∧ Transfer s i j ∧ out = Op.move i j
  | .release x => ∃ i, own x i ∧ out = Op.drop i
  | .clear x => ∃ i, Place s x i ∧ out = Op.clear i
  | .save d x => ∃ i a, bank d i ∧ val x a ∧ out = Op.bank (.save i a)
  | .restore d x => ∃ i j, bank d i ∧ bank x j ∧ out = Op.bank (.restore i j)
  | .cleanup => out = Op.bank .cleanup

theorem resolve_iff (c : Command) : resolveOp p s c.words = .ok out ↔ Meaning s c out := by
  rw [reader]
  cases c <;> simp only [Command.read,Meaning,Command.words,Command.fields,Command.opcode,List.map_cons,List.map_nil,
    Vive.Frontend.bankOperation,bind_assoc,pure_bind]
  all_goals simp only [Header.bind_iff,transfer_iff,typed_iff,Place,word_iff,nameIndex_iff,wordArg_iff,
    pure,Except.pure,Except.ok.injEq]
  all_goals simp [exists_and_left,eq_comm]

end ViveProofs.CoreSyntax.SystemOp
