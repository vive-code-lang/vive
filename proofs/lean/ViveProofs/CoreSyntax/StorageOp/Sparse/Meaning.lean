-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Sparse.Resident
import ViveProofs.CoreSyntax.StorageOp.Sparse.Ticket

/-! Source meanings for indexed storage and destination arenas.
    Every transfer selects the precise index and element type.
    Ticket operations identify their view and claim separately. -/
namespace ViveProofs.CoreSyntax.StorageOp.Sparse
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)
open Args (one two three four)

def Item (s : OperandScope) (f : Nat → Arg → Nat → Op) (a index b : String) (op : Op) :=
  ∃ i w j, Pair s a b id i j ∧ SystemOp.Word s index w ∧ f i w j = op

def Meaning (records : List Record) (s : OperandScope) (ws : List String) (op : Op) :=
  let dst := fun a => Typed s a .word
  let word := SystemOp.Word s
  let table := Target s
  let read := Visible s Ty.slots
  match ws with
  | ["slots.prepare",pool,n] => two (fun i size => Operation.destination (.prepare i size)) (Owned s Ty.destinations pool) (word n) op
  | ["slots.claim",ticket,view,index] =>
    ∃ i j t w, Ticket s view ticket i j t ∧ word index w ∧ Operation.destination (.claim j i w) = op
  | ["slots.fill",view,ticket,src] =>
    ∃ i j t k, Ticket s view ticket i j t ∧ Typed s src t k ∧ Operation.destination (.fill i j k) = op
  | ["slots.cancel",view,ticket] =>
    ∃ i j t, Ticket s view ticket i j t ∧ Operation.destination (.cancel i j) = op
  | ["slots.finish",out,pool] =>
    ∃ i j, Pair s out pool Ty.destinations i j ∧ Operation.destination (.finish i j) = op
  | ["slots.init",a,b] => two Op.sinit (table a) (word b) op
  | ["slots.reserve",a,b] => two Op.reserve (table a) (word b) op
  | ["slots.len",a,b] => two Op.slen (dst a) (read b) op
  | ["slots.mask",a,b,start] => three Op.smask (dst a) (read b) (word start) op
  | ["slots.find",a,b,start,limit] => four Op.sfind (dst a) (read b) (word start) (word limit) op
  | ["slots.capacity",a,b] => two Op.scap (dst a) (read b) op
  | ["slots.has",a,b] => two Op.shas (read a) (word b) op
  | ["slots.borrow",a,b,index] => ∃ i t j w, Input s b i t ∧ Ref s a t j ∧ word index w ∧ Op.borrowCell j i w = op
  | ["slots.put",a,index,b] => Item s Op.sput a index b op
  | ["slots.take",a,index,b] => Item s Op.stake a index b op
  | ["slots.exchange_field",a,index,field,item] => Exchange records s a index field item op
  | ["slots.release_empty",a] => one Op.releaseEmpty (table a) op
  | ["slots.rotate",a,b,c,d] => four Op.srotate (table a) (word b) (word c) (word d) op
  | ["slots.move_within",a,b,c,d] => four Op.smoveWithin (table a) (word b) (word c) (word d) op
  | ["slots.move",a,i,b,j] => ∃ x y u v, Pair s a b Ty.slots x y ∧ word i u ∧ word j v ∧ Operation.smove x u y v = op
  | _ => False

end ViveProofs.CoreSyntax.StorageOp.Sparse
