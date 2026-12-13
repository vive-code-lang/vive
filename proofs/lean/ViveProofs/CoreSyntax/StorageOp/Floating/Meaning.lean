-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Floating.Access
import ViveProofs.CoreSyntax.StorageOp.Args

/-! Each arithmetic operand has the destination precision.
    Bit reinterpretation, conversion and numeric construction
    identify their input types individually. -/
namespace ViveProofs.CoreSyntax.StorageOp.Floating
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)

def Bits (s : OperandScope) (dst : String) (args : List String) (op : Op) :=
  ∃ a j p i, args = [a] ∧ Typed s a (.fp p) j ∧ Typed s dst .word i ∧
    .scalar i (.bits p j) = op

def Expression (s : OperandScope) (p : Vive.IEEE.Precision) (dst : Nat) (name : String)
    (args : List String) (out : Op) :=
  let emit : ScalarInstr → Op := Operation.scalar dst
  let r := (Typed s · (.fp p))
  match name, args with
  | "fp.from_bits", [a] => Args.one (fun x => emit (.fromBits p x)) (SystemOp.Word s a) out
  | "fp.from_bits", [a,b] => Args.two (fun x y => emit (.fromBits p (if p == Vive.IEEE.Precision.binary32 then x else y)))
      (SystemOp.Word s a) (SystemOp.Word s b) out
  | "fp.of_word", [a] => Args.one (fun x => emit (.ofWord p x)) (SystemOp.Word s a) out
  | "fp.convert", [a] => Convert s p dst a out
  | "fp.neg", [a] => Args.one (fun x => emit (.neg p x)) (r a) out
  | "fp.sqrt", [a] => Args.one (fun x => emit (.sqrt p x)) (r a) out
  | "fp.add", [a,b] => Args.two (fun x y => emit (.binary p .add x y)) (r a) (r b) out
  | "fp.sub", [a,b] => Args.two (fun x y => emit (.binary p .sub x y)) (r a) (r b) out
  | "fp.mul", [a,b] => Args.two (fun x y => emit (.binary p .mul x y)) (r a) (r b) out
  | "fp.div", [a,b] => Args.two (fun x y => emit (.binary p .div x y)) (r a) (r b) out
  | "fp.fma", [a,b,c] => Args.three (fun x y z => emit (.fma p x y z)) (r a) (r b) (r c) out
  | _, _ => False

def Meaning (s : OperandScope) (key dst : String) (args : List String) (op : Op) :=
  if key = "fp.bits" then Bits s dst args op
  else ∃ i p, Typed s dst (.fp p) i ∧ Expression s p i key args op

end ViveProofs.CoreSyntax.StorageOp.Floating
