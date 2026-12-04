-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.WordOp.Width
import ViveProofs.CoreSyntax.StorageOp.Args

/-! Sign extension is an arithmetic shift with a zero count.
    Division and remainder share the two word inputs and have
    distinct destination names. -/
namespace ViveProofs.CoreSyntax.StorageOp.WordOp
open Vive.Core
open Check (OperandScope)
open Args (two three four)

def Primitive (s : OperandScope) (ws : List String) (op : Op) :=
  let dst := fun n => SystemOp.Typed s n .word
  let w := SystemOp.Word s
  match ws with
  | ["set",x,a] => two Operation.set (dst x) (w a) op
  | ["clz",x,a] => two (Operation.countZeros .high) (dst x) (w a) op
  | ["ctz",x,a] => two (Operation.countZeros .low) (dst x) (w a) op
  | ["sext",x,a,bits] =>
    three (fun size i v => Operation.bin (.ashr size) i v (.lit 0 : Arg)) (Width bits) (dst x) (w a) op
  | ["sar",x,a,count,bits] =>
    four (fun size => Operation.bin (.ashr size)) (Width bits) (dst x) (w a) (w count) op
  | ["divmod",q,r,a,b] => q ≠ r ∧ four Operation.divmod (dst q) (dst r) (w a) (w b) op
  | _ => False

end ViveProofs.CoreSyntax.StorageOp.WordOp
