-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Args
import ViveProofs.CoreSyntax.StorageOp.Object.Bounds

/-! A window may lend fewer permissions than its parent. Typed
    windows retain the element type. A byte window onto typed storage
    requires a padding-free, unrestricted element after specialization. -/
namespace ViveProofs.CoreSyntax.StorageOp.Arrays
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)
open ObjectShape (describes)

inductive Window (rs : List Record) : Ty → Ty → ObjectShape.Opening → Prop where
  | fromBytes (raw : Ty.isByteView src) (item : describes rs shape t) :
      Window rs src (.view w t) ⟨shape.layout,.fromBytes⟩
  | same (item : describes rs shape t) :
      Window rs (.view p t) (.view w t) ⟨shape.layout,.same⟩
  | toBytes (raw : Ty.isByteView dst) (item : describes rs shape t)
      (plain : TypeGrowth.isGround t → shape.bytePlain) :
      Window rs (.view p t) dst ⟨shape.layout,.toBytes⟩

def Opening (rs : List Record) (s : OperandScope) (a b first n : String) (op : Op) (integerBytes := false) :=
  ∃ i j t repr, Loan s a t i ∧ SystemOp.Place s b j ∧
    (integerBytes → (s.slot j).ty.isIntegerView ∧ t.isByteView) ∧
    (t.isExclusiveView → (s.slot j).ty.isExclusiveView) ∧ Window rs (s.slot j).ty t repr ∧
    Args.two (fun x y => (Operation.object (.view i j x y repr) : Op))
      (SystemOp.Word s first) (SystemOp.Word s n) op

def Target (t : Ty) (parent : Bool) (goal : Option Ty) : Prop :=
  match t with
  | .bytes => goal = none
  | .mutbytes => goal = none ∧ parent
  | .packedBytes w _ => goal = none ∧ (w → parent)
  | .view write elem => goal = some elem ∧ (write → parent)
  | _ => False

def Project (rs : List Record) (s : OperandScope) (a b n : String) (path : List String) (op : Op) :=
  ∃ i j write outer dst goal pr index, Typed s b (.view write outer) j ∧
    Loan s a dst i ∧ Target dst write goal ∧ Object.Selection rs outer goal path pr ∧
    SystemOp.Word s n index ∧ Operation.object (.project i j index pr) = op

def Length (s : OperandScope) (a b : String) (op : Op) :=
  ∃ i j w t, Typed s b (.view w t) j ∧ Typed s a .word i ∧ Operation.len i j = op

def Read (rs : List Record) (s : OperandScope) (a b n : String) (op : Op) :=
  ∃ i j w t index shape, Typed s b (.view w t) j ∧ Typed s a t i ∧ SystemOp.Word s n index ∧
    describes rs shape t ∧ Operation.object (.read i j index shape) = op

def Write (rs : List Record) (s : OperandScope) (a n b : String) (op : Op) :=
  ∃ i j t index shape, Typed s a (.view true t) i ∧ Typed s b t j ∧ SystemOp.Word s n index ∧
    describes rs shape t ∧ Operation.object (.write i index j shape) = op

end ViveProofs.CoreSyntax.StorageOp.Arrays
