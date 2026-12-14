-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Operands
import ViveProofs.CoreSyntax.StorageOp.Args
import ViveProofs.CoreSyntax.StorageOp.Guards

/-! Permissions for reading byte views and creating bounded
    child windows. A mutable child needs a mutable parent. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bytes
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)

def ViewType (ty : Ty) := ty.octetCarrier = .bytes ∨ ty.octetCarrier = .mutbytes

theorem viewType_iff : ty.octetCarrier.isByteView = true ↔ ViewType ty := by
  unfold ViewType Ty.octetCarrier
  split
  · rename_i w
    cases w <;> simp [Ty.bytesOf,Ty.isByteView]
  · cases ty <;> simp [Ty.isByteView,Ty.byteCarrier]
    case packedBytes w f ne => cases w <;> simp [Ty.bytesOf]

def View (s : OperandScope) (n : String) (i : Nat) := SystemOp.Place s n i ∧ ViewType (s.slot i).ty

theorem view_iff (s : OperandScope) (name : String) :
    (do
      let i ← s.index name
      unless (s.slot i).ty.octetCarrier.isByteView do throw s!"'{name}' is not a byte view"
      return i) = .ok i ↔ View s name i := by
  simp only [pure_bind,refused_bind,Header.bind_iff,require,viewType_iff,pure,Except.pure,Except.ok.injEq,View,SystemOp.Place]
  simp

def Editable (s : OperandScope) (n : String) (i : Nat) :=
  SystemOp.Place s n i ∧ (s.slot i).ty.octetCarrier = .mutbytes

theorem editable_iff (s : OperandScope) (name : String) :
    (do
      let i ← s.index name
      let slot := s.slot i
      unless slot.ty.octetCarrier == Ty.mutbytes do throw (Check.typeMismatch slot (.bytesOf true slot.ty.packedFormat?))
      return i) = .ok i ↔ Editable s name i := by
  simp only [pure_bind,refused_bind,Header.bind_iff,require,beq_iff_eq,
    pure,Except.pure,Except.ok.injEq,Editable,SystemOp.Place]
  simp

def Permission (s : OperandScope) (dst src : Nat) :=
  let d := (s.slot dst).ty
  let p := (s.slot src).ty
  Local s dst ∧ dst ≠ src ∧ (d.isExclusiveView → p.isExclusiveView) ∧
    (d.packedFormat? = none ∨ p.packedFormat? = none ∨ d.packedFormat? = p.packedFormat? ∨
      (p.packedFormat?.any PackedFormat.isPacket ∧ ¬d.packedFormat?.any PackedFormat.isPacket))

theorem permission_iff (_d : View s a i) (v : View s b j) :
    (¬((i < s.arguments && (s.slot i).origins.isNone) || i == j) ∧
      (s.slot i).ty.acceptsByteWindow (s.slot j).ty) ↔ Permission s i j := by
  have parent := viewType_iff.mpr v.2
  cases e : (s.slot i).origins <;> cases w : (s.slot i).ty.isExclusiveView <;>
    simp [Ty.acceptsByteWindow,Permission,Local,e,w,parent,and_assoc,or_assoc]

def SpanSource (s : OperandScope) (name : String) (src : Nat) :=
  SystemOp.Place s name src ∧ (s.slot src).ty ∈ [Ty.owner,.span,.ref .owner]

def Span (s : OperandScope) (dst src start count : String) (op : Op) :=
  ∃ i j, Typed s dst .span i ∧ SpanSource s src j ∧ s.arguments ≤ i ∧
    Args.two (Operation.openSpan i j) (SystemOp.Word s start) (SystemOp.Word s count) op

end ViveProofs.CoreSyntax.StorageOp.Bytes
