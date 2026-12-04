-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Bytes.Series
import ViveProofs.CoreSyntax.Types.Expression

/-! Owner and span loads use word elements. Byte loads and
    stores use an explicit byte layout or the single-octet
    default. The source spelling chooses the descriptor type. -/
namespace ViveProofs.CoreSyntax.StorageOp.Bytes
open Vive.Core
open Check (OperandScope)
open Args (two three four)
open SystemOp (Typed)

def LayoutName (name : String) (l : ByteLayout) := name = l.spelling

def Meaning (s : OperandScope) (ws : List String) (op : Op) :=
  let owner := fun n => Typed s n .owner
  let span := fun n => Typed s n .span
  let dst := fun n => Typed s n .word
  let mutableView := fun n => Typed s n .mutbytes
  let w := SystemOp.Word s
  match ws with
  | ["alloc",a,b] | ["owner.new",a,b] => two Operation.alloc (owner a) (w b) op
  | ["grow",a,b] | ["owner.grow",a,b] => two Operation.reserve (owner a) (w b) op
  | "owner.from"::a::vs => two Operation.fromWords (owner a) (Types.Each w vs) op
  | ["store",a,b,c] | ["owner.store",a,b,c] => three Operation.store (owner a) (w b) (w c) op
  | ["load",a,b,c] | ["owner.load",a,b,c] => three Operation.load (dst a) (owner b) (w c) op
  | ["owner.len",a,b] => two Operation.len (dst a) (owner b) op
  | "bytes.window"::a::b::start::count::args => Window s a b start count args op
  | ["span.open",a,b,start,count] => Span s a b start count op
  | ["span.len",a,b] => two Operation.len (dst a) (span b) op
  | ["span.load",a,b,c] => three Operation.load (dst a) (span b) (w c) op
  | ["bytes.len",a,b] => two Operation.len (dst a) (View s b) op
  | ["bytes.load",a,b,c] => three (fun i j n => Operation.byteLoad i j n .u8) (dst a) (View s b) (w c) op
  | ["bytes.read",a,b,c,l] => four Operation.byteLoad (dst a) (View s b) (w c) (LayoutName l) op
  | ["bytes.store",a,b,c] => three (fun i j n => Operation.byteStore i j n .u8) (mutableView a) (w b) (w c) op
  | ["bytes.write",a,b,l,c] => four Operation.byteStore (mutableView a) (w b) (w c) (LayoutName l) op
  | ["slice.read",a,b,n,l] => four Operation.octetLoad (dst a) (Typed s b (.slice .octet)) (w n) (LayoutName l) op
  | ["bytes.equal",a,b,c] => three Operation.equalViews (dst a) (View s b) (View s c) op
  | _ => False

end ViveProofs.CoreSyntax.StorageOp.Bytes
