-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.SystemOp.Scope

/-! A typed word operand selects its actual first slot, or
    denotes an unsigned decimal or hexadecimal word literal. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Ty Arg)
open Vive.Core.Check (OperandScope slotIndex slotIndex_iff indexedSlot)

def Register (d : Proc) (name : String) (ty : Ty) (i : Nat) :=
  name ∈ d.slots.map (·.name) ∧ i = (d.slots.map (·.name)).idxOf name ∧ (Vive.Core.Check.slotAt d i).ty = ty

private theorem register_iff : SystemOp.Typed (OperandScope.ofProc d) name ty i ↔ Register d name ty i := by
  rw [SystemOp.Typed,SystemOp.Place,OperandScope.index_iff,slotIndex_iff,
    show (OperandScope.ofProc d).slot i = Vive.Core.Check.slotAt d i from indexedSlot d i,Register,and_assoc]

theorem typed_iff : (OperandScope.ofProc d).typed name ty = .ok i ↔ Register d name ty i :=
  SystemOp.typed_iff.trans register_iff

theorem Register.slot (r : Register d name ty i) : slotIndex d name = .ok i :=
  (Vive.Core.Check.slotIndex_iff ..).mpr ⟨r.1,r.2.1⟩

inductive Bound (d : Proc) (s : String) : Arg → Prop
  | literal (h : Physical.Numeral s w.toNat) : Bound d s (.lit w)
  | slot (plain : SystemOp.Unnumbered s) (place : Register d s .word i) : Bound d s (.reg i)

theorem bound_iff : (OperandScope.ofProc d).word s = .ok v ↔ Bound d s v := by
  rw [SystemOp.word_iff]
  constructor
  · intro h; cases h with
    | literal num => exact .literal num
    | register no place => exact .slot no (register_iff.mp place)
  · intro h; cases h with
    | literal num => exact .literal num
    | slot no place => exact .register no (register_iff.mpr place)

end ViveProofs.CoreSyntax.Ebnf.StorageCall
