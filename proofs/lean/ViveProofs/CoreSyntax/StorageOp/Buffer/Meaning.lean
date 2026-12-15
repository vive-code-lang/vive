-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Buffer.Access

/-! The constructor and argument order of each ordinary buffer
    instruction. Each operand either names a typed descriptor or
    supplies a word value, with a common element for transfers. -/
namespace ViveProofs.CoreSyntax.StorageOp.Buffer
open Vive.Core (Ty Op Operation)
open Vive.Core.Check (OperandScope)
open SystemOp (Typed)
open Args (one two three four)

def Transfer (s : OperandScope) (kind : Ty → Ty) (a b : String) (f : Nat → Nat → Op) (op : Op) :=
  ∃ i j, Pair s a b kind i j ∧ f i j = op

theorem transfer_iff : Transfer s kind a b f op ↔
    ∃ i, s.index a = .ok i ∧ ∃ t, (s.slot i).ty = .buf t ∧ ∃ j, Typed s b (kind t) j ∧ f i j = op :=
  ⟨fun ⟨i,j,⟨t,⟨idx,v⟩,q⟩,e⟩ => ⟨i,idx,t,v,j,q,e⟩,fun ⟨i,idx,t,v,j,q,e⟩ => ⟨i,j,⟨t,⟨idx,v⟩,q⟩,e⟩⟩

def Meaning (s : OperandScope) (ws : List String) (op : Op) :=
  let buf := Target s
  let read := Visible s Ty.buf
  let word := SystemOp.Word s
  let dst := fun x => Typed s x .word
  match ws with
  | ["buffer.init",a,n] => two Operation.init (buf a) (word n) op
  | ["buffer.reserve",a,n] => two Operation.reserve (buf a) (word n) op
  | ["buffer.shrink_to",a,n] => two Operation.shrinkTo (buf a) (word n) op
  | ["buffer.len",a,b] => two Operation.len (dst a) (read b) op
  | ["buffer.capacity",a,b] => two Operation.capacity (dst a) (read b) op
  | ["buffer.borrow",a,b,index] =>
    ∃ src t i w, Input s b src t ∧ Ref s a t i ∧ word index w ∧ Operation.borrowCell i src w = op
  | ["buffer.from_cell",a,b] => Transfer s Ty.cell a b (fun i j => Operation.cellStorage i j false) op
  | ["buffer.put",a,b] => Transfer s id a b Operation.put op
  | ["buffer.take",a,b] => Transfer s id a b Operation.take op
  | ["buffer.exchange",a,index,b] =>
    ∃ i x j, Pair s a b id i j ∧ word index x ∧ Operation.exchange i x j = op
  | ["buffer.swap",a,left,right] => three Operation.swap (buf a) (word left) (word right) op
  | ["buffer.copy_within",a,first,stop,dest] => four Operation.copyWithin (buf a) (word first) (word stop) (word dest) op
  | ["buffer.extend_within",a,first,stop] => three Operation.extendWithin (buf a) (word first) (word stop) op
  | ["buffer.extend_from_slice",a,b] => Transfer s Ty.slice a b Operation.appendSlice op
  | ["buffer.reverse_range",a,first,n] => three Operation.reverseRange (buf a) (word first) (word n) op
  | ["buffer.fill",a,first,stop,b] =>
    ∃ i x y j, Pair s a b id i j ∧ word first x ∧ word stop y ∧ Operation.fillRange i (some x) y j = op
  | ["buffer.extend_to",a,stop,b] =>
    ∃ i y j, Pair s a b id i j ∧ word stop y ∧ Operation.fillRange i none y j = op
  | ["buffer.copy_from_slice",a,first,stop,b] =>
    ∃ i j x y, Pair s a b Ty.slice i j ∧ word first x ∧ word stop y ∧ Operation.copyFromSlice i x y j = op
  | ["buffer.release_empty",a] => one Operation.releaseEmpty (buf a) op
  | _ => False

end ViveProofs.CoreSyntax.StorageOp.Buffer
