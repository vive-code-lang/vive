-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Args
import ViveProofs.CoreSyntax.StorageOp.Object.Bounds

/-! A typed view keeps the parent's mutability. Opening a typed
    child of a typed parent requires the same element type.
    A projection follows the selected type and layout route. -/
namespace ViveProofs.CoreSyntax.StorageOp.Arrays
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)
open ObjectShape (describes)

def Parent (ty : Ty) (writable : Bool) (element : Ty) :=
  ty = .mutbytes ∨ (ty = .bytes ∧ writable = false) ∨
    ∃ write, ty = .view write element ∧ (writable → write = true)

def Opening (rs : List Record) (s : OperandScope) (a b first n : String) (op : Op) :=
  ∃ i j w t shape, Loan s a (.view w t) i ∧ SystemOp.Place s b j ∧
    Parent (s.slot j).ty w t ∧ describes rs shape t ∧
    Args.two (fun x y => (Operation.object (.view i j x y ⟨shape.layout,(s.slot j).ty.isTypedView⟩) : Op))
      (SystemOp.Word s first) (SystemOp.Word s n) op

def Target (t : Ty) (parent : Bool) (goal : Option Ty) : Prop :=
  match t with
  | .bytes => goal = none
  | .mutbytes => goal = none ∧ parent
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
