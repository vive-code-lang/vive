-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Buffer.Access

/-! Compaction takes an owned buffer with the cursor's element
    type. The transfer commands preserve that type in the item,
    returning the final element through a local reference. -/
namespace ViveProofs.CoreSyntax.StorageOp.Compact
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)

def Open (s : OperandScope) (dst src : String) (start : Arg → Prop) (op : Op) :=
  ∃ b elem, Typed s src (.buf elem) b ∧
    Args.two (fun i w => Operation.compactOpen i b w) (Typed s dst (.compact elem)) start op

def Visit (s : OperandScope) (f : Nat → Nat → Op) (src item : String) (op : Op) :=
  ∃ c elem, Typed s src (.compact elem) c ∧ Args.one (f c) (Typed s item elem) op

def Meaning (s : OperandScope) (ws : List String) (op : Op) :=
  match ws with
  | ["compact.len",dst,src] =>
    Args.two (fun c i => Operation.len i c) (Visible s Ty.compact src) (Typed s dst .word) op
  | ["compact.last",dst,src] =>
    ∃ c elem, Readable s Ty.compact src c elem ∧ Args.one (Operation.compactLast · c) (Ref s dst elem) op
  | ["compact.open",dst,src] => Open s dst src (· = (.lit 0 : Arg)) op
  | ["compact.open",dst,src,start] => Open s dst src (SystemOp.Word s start) op
  | ["compact.close",dst,src] =>
    ∃ c elem, Typed s src (.compact elem) c ∧ Args.one (Operation.compactClose · c) (Typed s dst (.buf elem)) op
  | ["compact.next",src,item] => Visit s Operation.compactNext src item op
  | ["compact.next_back",src,item] => Visit s Operation.compactNextBack src item op
  | ["compact.keep",src,item] => Visit s Operation.compactKeep src item op
  | _ => False

end ViveProofs.CoreSyntax.StorageOp.Compact
