-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Resolve
import ViveProofs.CoreSyntax.StorageOp.Args
import ViveProofs.CoreSyntax.StorageOp.Guards

/-! Permissions for reading byte views and creating bounded
    child windows. A mutable child needs a mutable parent. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bytes
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)

def ViewType (ty : Ty) := ty = .bytes ∨ ty = .mutbytes

theorem viewType_iff : ty.isByteView = true ↔ ViewType ty := by
  cases ty <;> simp [Ty.isByteView,ViewType]

def View (s : OperandScope) (n : String) (i : Nat) := SystemOp.Place s n i ∧ ViewType (s.slot i).ty

theorem view_iff (s : OperandScope) (name : String) :
    (do
      let i ← s.index name
      unless (s.slot i).ty.isByteView do throw s!"'{name}' is not a byte view"
      return i) = .ok i ↔ View s name i := by
  simp only [pure_bind,refused_bind,Header.bind_iff,require,viewType_iff,pure,Except.pure,Except.ok.injEq,View,SystemOp.Place]
  simp

def Permission (s : OperandScope) (dst src : Nat) :=
  Local s dst ∧ dst ≠ src ∧ ((s.slot dst).ty = .mutbytes → (s.slot src).ty = .mutbytes)

private theorem access (dst src : Ty) (d : ViewType dst) (s : ViewType src) :
    dst.acceptsCallArg src ↔ (dst = .mutbytes → src = .mutbytes) := by
  rcases d with rfl|rfl <;> rcases s with rfl|rfl <;> decide

theorem permission_iff (d : View s a i) (v : View s b j) :
    (¬((i < s.arguments && (s.slot i).origins.isNone) || i == j) ∧
      (s.slot i).ty.acceptsCallArg (s.slot j).ty) ↔ Permission s i j := by
  rw [access _ _ d.2 v.2]
  cases e : (s.slot i).origins <;> simp [Permission,Local,e,and_assoc]

def SpanSource (s : OperandScope) (name : String) (src : Nat) :=
  SystemOp.Place s name src ∧ (s.slot src).ty ∈ [Ty.owner,.span,.ref .owner]

def Span (s : OperandScope) (dst src start count : String) (op : Op) :=
  ∃ i j, Typed s dst .span i ∧ SpanSource s src j ∧ s.arguments ≤ i ∧
    Args.two (Operation.openSpan i j) (SystemOp.Word s start) (SystemOp.Word s count) op

end ViveProofs.CoreSyntax.StorageOp.Bytes
