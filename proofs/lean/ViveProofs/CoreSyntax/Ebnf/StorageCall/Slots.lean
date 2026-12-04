-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Operands
import ViveProofs.CoreSyntax.SystemOp.Scope

/-! A typed word operand selects its actual first slot, or
    denotes an unsigned decimal or hexadecimal word literal. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Slot Ty Arg Result wordLiteral?)
open Vive.Core.Check (typedSlot slotIndex expectTy wordArg)

def Register (d : Proc) (name : String) (ty : Ty) (i : Nat) :=
  name ∈ d.slots.map (·.name) ∧ i = (d.slots.map (·.name)).idxOf name ∧ (Vive.Core.Check.slotAt d i).ty = ty

theorem typed_iff : typedSlot d name ty = .ok i ↔ Register d name ty i := by
  rw [Vive.Core.Check.typedSlot_iff,Vive.Core.Check.slotIndex_iff,Register,and_assoc]

theorem Register.slot (r : Register d name ty i) : slotIndex d name = .ok i :=
  (Vive.Core.Check.slotIndex_iff ..).mpr ⟨r.1,r.2.1⟩

inductive Bound (d : Proc) (s : String) : Arg → Prop
  | literal (h : Physical.Numeral s w.toNat) : Bound d s (.lit w)
  | slot (plain : SystemOp.Unnumbered s) (place : Register d s .word i) : Bound d s (.reg i)

theorem bound_iff : wordArg d s = .ok v ↔ Bound d s v := by
  unfold wordArg
  constructor
  · intro h
    obtain ⟨lit,read,rest⟩ := Vive.Core.Result.bind_ok h
    cases lit with
    | some w => cases rest; exact .literal (Physical.word_iff.mp read)
    | none =>
      simp only [pure_bind] at rest
      obtain ⟨i,slot,eq⟩ := Vive.Core.Result.bind_ok rest
      cases eq
      exact .slot (SystemOp.unnumbered.mp read) (typed_iff.mp slot)
  · intro h
    cases h with
    | literal num => simp [Physical.word_iff.mpr num,bind,Except.bind,pure,Except.pure]
    | slot no r => simp [SystemOp.unnumbered.mpr no,typed_iff.mpr r,bind,Except.bind,pure,Except.pure]

end ViveProofs.CoreSyntax.Ebnf.StorageCall
