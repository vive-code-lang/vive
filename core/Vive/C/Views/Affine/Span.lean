-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Narrow
import Vive.C.Views.Worker.Dispatch

/-! Match a width and affine index to the actual travel, origin
    and minimum clauses of the preheader. -/
namespace Vive.C.Views.Affine
open Scalar (Place Expr)

def Base (g : Guard) (vars : Vars) (r : Span) (base : Option Nat) : Prop :=
  match r.base,base with
  | none,none => True
  | some p,some i => .base r.toExtent p ∈ g.spans ∧ word? vars p = some i
  | _,_ => False
instance : Decidable (Base g vars r b) := by unfold Base; split <;> infer_instance

def Envelope (g : Guard) (vars : Vars) (f : Form) (key : Place) (width : Nat) : Term → Prop
  | .travel r =>
    r.view=key ∧ .minimum r.toExtent ∈ g.spans ∧ Base g vars r f.base ∧
    f.divisor=r.divisor.toNat ∧ f.step ≤ r.step.toNat ∧ f.offset + width ≤ r.minimum.toNat
  | _ => False
instance : Decidable (Envelope g vars f key width t) := by unfold Envelope; split <;> infer_instance

def Covers (g : Guard) (vars : Vars) (env : Env) (view : Place) (index : Expr) (width : Nat) :=
  match analyze vars env index with
  | none => False
  | some f => ∃ term ∈ g.spans, Envelope g vars f view width term
instance : Decidable (Covers g vars env view index width) := by unfold Covers; split <;> infer_instance

def extentExpr (view : Place) := Counted.operand (.field view "len")

def checkedByte (t : Transfer) := Expr.binary .lt t.index (extentExpr t.view)

def removedByte (b : Option Expr) (t : Transfer) (check : Option Expr) :=
  check = some (b.elim (checkedByte t) fun remain => .andAlso (checkedByte t) remain)
instance : Decidable (removedByte b t check) := by unfold removedByte; infer_instance

def checkedField (t : Packed) :=
  let width := Expr.literal .int t.layout.bytes
  let len := extentExpr t.view
  Expr.orElse (.binary .lt len width) (.binary .gt (.load (.temp 0)) (.binary .sub len width))

def removedField (t : Packed) (refusal : Option (Expr × String)) : Prop :=
  match refusal with
  | none => False
  | some (guard_,label) =>
    guard_ = t.refusal.elim (checkedField t) (fun pair => Expr.orElse (checkedField t) pair.1) ∧
    t.refusal.all (fun pair => pair.2 == label)
instance : Decidable (removedField t r) := by unfold removedField; split <;> infer_instance

def relaxed (g : Guard) (vars : Vars) (env : Env) (hot cold : Block) :=
  match hot,cold with
  | .assign lhs x k, .assign rhs y j => lhs = rhs ∧ k = j ∧ matchingWidth vars lhs x y
  | .byte test t,.byte condition u =>
    t.toOperands = u.toOperands ∧ t.success = u.success ∧ (test.isSome → t.failure = u.failure) ∧
    removedByte test t condition ∧ Covers g vars env t.view t.index 1
  | .packed t,.packed u =>
    u = {t with refusal := u.refusal} ∧ removedField t u.refusal ∧ Covers g vars env t.view t.index t.layout.bytes
  | _,_ => False
instance : Decidable (relaxed g vars env a b) := by unfold relaxed; split <;> infer_instance

def Similar (g : Guard) (vars : Vars) (env : Env) (a b : Block) := a = b ∨ relaxed g vars env a b
instance : Decidable (Similar g vars env a b) := by unfold Similar; infer_instance

end Vive.C.Views.Affine
