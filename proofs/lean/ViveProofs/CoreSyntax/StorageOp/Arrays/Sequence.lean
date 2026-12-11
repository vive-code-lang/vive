-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeBindings
import ViveProofs.CoreSyntax.StorageOp.Access
import ViveProofs.CoreSyntax.StorageOp.Args

/-! Fixed arrays support typed filling, length, borrowing
    and exchange. Slices may be opened from arrays, buffers
    and compaction cursors, including shared references. -/
namespace ViveProofs.CoreSyntax.StorageOp.Arrays
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)

def ArraySource (s : OperandScope) (a : String) (i n : Nat) (t : Ty) :=
  SystemOp.Place s a i ∧ (s.slot i).ty.referent = .array n t

def Fill (rs : List Record) (s : OperandScope) (a b : String) (op : Op) :=
  ∃ i n t, Typed s a (.array n t) i ∧ Admits rs .duplicate t ∧
    Args.one (fun j => Operation.object (.fill i j n)) (Typed s b t) op

def ArrayLength (s : OperandScope) (a b : String) (op : Op) :=
  ∃ j n t, ArraySource s b j n t ∧ Args.one (Operation.len · j) (Typed s a .word) op

def Get (s : OperandScope) (a b idx : String) (op : Op) :=
  ∃ j n t, ArraySource s b j n t ∧ Args.two (fun i x => Operation.borrowCell i j x) (Ref s a t) (SystemOp.Word s idx) op

def Exchange (s : OperandScope) (a idx b : String) (op : Op) :=
  ∃ i n t, Typed s a (.array n t) i ∧ Args.two (Operation.exchange i) (SystemOp.Word s idx) (Typed s b t) op

def Range (t elem : Ty) :=
  t = .slice elem ∨ t.referent = .buf elem ∨ t.referent = .compact elem ∨ ∃ n, t.referent = .array n elem

def SliceOpen (s : OperandScope) (a b first count : String) (op : Op) :=
  ∃ j t, SystemOp.Place s b j ∧ Range (s.slot j).ty t ∧
    Args.three (fun i lo n => Operation.openSlice i j lo n) (Loan s a (.slice t)) (SystemOp.Word s first) (SystemOp.Word s count) op

def SliceLength (s : OperandScope) (a b : String) (op : Op) :=
  Args.two (fun j i => Operation.len i j) (Owned s Ty.slice b) (Typed s a .word) op

def SliceEqual (s : OperandScope) (dst a b : String) (op : Op) :=
  ∃ src, SystemOp.Place s a src ∧ (s.slot src).ty.isIntegerSlice ∧
    Args.two (fun i j => Operation.equalViews i src j) (Typed s dst .word) (Typed s b (s.slot src).ty) op

def Item (s : OperandScope) (dst : String) (t : Ty) (i j : Nat) (x : Arg) (op : Op) :=
  if t = .bytes then Typed s dst .bytes i ∧ s.arguments ≤ i ∧ Operation.host (.get i j x) = op
  else Ref s dst t i ∧ Operation.borrowCell i j x = op

def SliceGet (s : OperandScope) (a b idx : String) (op : Op) :=
  ∃ j t i x, Typed s b (.slice t) j ∧ SystemOp.Word s idx x ∧ Item s a t i j x op

end ViveProofs.CoreSyntax.StorageOp.Arrays
