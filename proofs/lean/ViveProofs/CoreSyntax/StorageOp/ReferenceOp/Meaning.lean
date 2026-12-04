-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.ReferenceOp.Place

/-! The direct reference and cell operations. Each move into
    or out of a cell identifies the slot with its element type. -/
namespace ViveProofs.CoreSyntax.StorageOp.ReferenceOp
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)

def Move (s : OperandScope) (f : Nat → Nat → Op) (a b : String) (op : Op) :=
  ∃ i, SystemOp.Place s b i ∧ Args.one (f · i) (Typed s a (.cell (s.slot i).ty)) op

def LocalRef (s : OperandScope) (a b : String) (op : Op) :=
  ∃ i, SystemOp.Place s b i ∧ Args.one (Op.borrow · i {}) (Ref s a (s.slot i).ty) op

def Value (s : OperandScope) (t : Ty) (a b : String) (op : Op) :=
  Args.two (fun i j => Op.readPlace i j t ⟨true,[]⟩) (Typed s a t) (Typed s b (.ref t)) op

def Meaning (rs : List Record) (s : OperandScope) (ws : List String) (op : Op) :=
  match ws with
  | "borrow.place"::a::b::keys => Borrow rs s a b keys op
  | "read.place"::a::b::keys => Read rs s a b keys op
  | ["ref.local",a,b] => LocalRef s a b op
  | ["ref.field",a,b,key] => Field rs s a b key op
  | ["ref.u8",a,b] => Value s .octet a b op
  | ["ref.word",a,b] => Value s .word a b op
  | ["ref.len",a,b] => Args.two Operation.len (Typed s a .word) (Typed s b (.ref .owner)) op
  | ["ref.load",a,b,n] =>
    Args.three Operation.load (Typed s a .word) (Typed s b (.ref .owner)) (SystemOp.Word s n) op
  | ["cell.new",a,b] => Move s Operation.cellNew a b op
  | ["cell.take",a,b] => Move s Operation.cellTake a b op
  | ["cell.borrow",a,b] => Cell s a b op
  | _ => False

end ViveProofs.CoreSyntax.StorageOp.ReferenceOp
