-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Integer.Domain
import ViveProofs.CoreSyntax.StorageOp.Integer.Literal

/-! An integer operand is a representable literal or an indexed
    register whose declared type equals the selected source type. -/
namespace ViveProofs.CoreSyntax.StorageOp.Integer
open Vive.Core
open Check (integerOperand OperandScope)

inductive Input (s : OperandScope) (source : Ty) (src : IntDomain) (assign : Bool) (text : String) : Arg → Prop where
  | literal (number : Number text n) (bounds : InRange src assign n) : Input s source src assign text (.lit (intWord n))
  | register (name : RegisterText text) (typed : SystemOp.Typed s text source i) : Input s source src assign text (.reg i)

theorem input_iff : integerOperand s source src assign text = .ok a ↔ Input s source src assign text a := by
  constructor
  · intro hit
    unfold integerOperand at hit
    obtain ⟨val,read,rest⟩ := Header.bind_iff.mp hit
    cases val with
    | none =>
      change (do return (.reg (←s.typed text source) : Arg)) = .ok a at rest
      obtain ⟨i,typed,emit⟩ := Header.bind_iff.mp rest
      cases emit
      exact .register (register_iff.mp read) (SystemOp.typed_iff.mp typed)
    | some n =>
      by_cases h : InRange src assign n
      · simp [inRange_iff.mpr h,pure,Except.pure,bind,Except.bind] at rest
        subst a
        exact .literal (number_iff.mp read) h
      · simp [mt inRange_iff.mp h,throw,bind,Except.bind] at rest
  · intro hit
    cases hit with
    | literal number bounds =>
      simp [integerOperand,number_iff.mpr number,inRange_iff.mpr bounds,pure,Except.pure,bind,Except.bind]
    | register name typed =>
      simp [integerOperand,register_iff.mpr name,SystemOp.typed_iff.mpr typed,pure,Except.pure,bind,Except.bind]

theorem Input.valid_on (names : Named s text) (t : Input s source src assign text a) : Role.integer.valid text := by
  cases t with
  | literal number _ => exact number.valid
  | register _ typed => exact .inl (.inl (names.typed typed))

theorem Input.valid (names : Names s) (t : Input s source src assign text a) : Role.integer.valid text :=
  Input.valid_on (names text) t

end ViveProofs.CoreSyntax.StorageOp.Integer
