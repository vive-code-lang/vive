-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Arrays.Views
import ViveProofs.CoreSyntax.StorageOp.Arrays.Sequence
import ViveProofs.CoreSyntax.Types.Expression

/-! The direct typed-array, view and slice operations, with
    the source argument order of the physical instruction. -/
namespace ViveProofs.CoreSyntax.StorageOp.Arrays
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)

def Find (s : OperandScope) (back : Bool) (a b needle : String) (op : Op) :=
  Args.three (fun dst src item => Operation.octetFind dst src item back)
    (Typed s a .word) (Typed s b (.slice .octet)) (Typed s needle .octet) op

def Table (s : OperandScope) (dst home : String) (rows : List String) (op : Op) :=
  ∃ i j ids, Typed s dst (.slice .bytes) i ∧ Typed s home .word j ∧
    s.arguments ≤ i ∧ s.arguments ≤ j ∧ Types.Each (fun row => Typed s row .bytes) rows ids ∧
    Operation.host (.table i j ids) = op

def Prefix (s : OperandScope) (place : String) (next : Nat → Nat → Ty → Prop) :=
  ∃ i n t, Typed s place (.arrayPrefix n t) i ∧ next i n t

def Meaning (rs : List Record) (s : OperandScope) (ws : List String) (op : Op) :=
  match ws with
  | ["slice.find_byte",a,b,x] => Find s false a b x op
  | ["slice.rfind_byte",a,b,x] => Find s true a b x op
  | ["view.open",a,b,i,n] => Opening rs s a b i n op
  | ["view.int_bytes",a,b,i,n] => Opening rs s a b i n op true
  | "view.project"::a::b::i::field => Project rs s a b i field op
  | ["view.len",a,b] => Length s a b op
  | ["view.read",a,b,i] => Read rs s a b i op
  | ["view.write",a,i,b] => Write rs s a i b op
  | ["array.begin",a] => Prefix s a fun i n _ => Operation.object (.beginPrefix i n) = op
  | ["array.open",a,b] => Prefix s a fun i n t =>
    Args.one (fun j => Operation.object (.openPrefix i j n)) (Typed s b (.array n t)) op
  | ["array.close",a,b] => Prefix s b fun i n t =>
    Args.one (fun j => Operation.object (.closePrefix j i n)) (Typed s a (.array n t)) op
  | ["prefix.put",a,b] => Prefix s a fun i n t =>
    Args.one (fun j => Operation.object (.pushPrefix i j n)) (Typed s b t) op
  | ["prefix.take",a,b] => Prefix s a fun i _ t =>
    Args.one (fun j => Operation.object (.popPrefix i j)) (Typed s b t) op
  | ["prefix.exchange",a,k,b] => Prefix s a fun i _ t =>
    Args.two (Operation.exchange i) (SystemOp.Word s k) (Typed s b t) op
  | ["array.fill",a,b] => Fill rs s a b op
  | ["array.len",a,b] => ArrayLength s a b op
  | ["array.get",a,b,i] => Get s a b i op
  | ["array.exchange",a,i,b] => Exchange s a i b op
  | "slice.table"::a::b::rows => Table s a b rows op
  | ["slice.open",a,b,i,n] => SliceOpen s a b i n op
  | ["slice.len",a,b] => SliceLength s a b op
  | ["slice.eq_words",dst,a,b] =>
    Args.three Operation.equalViews (Typed s dst .word) (Typed s a (.slice .word)) (Typed s b (.slice .word)) op
  | ["slice.equal",dst,a,b] => SliceEqual s dst a b op
  | ["slice.get",a,b,i] => SliceGet s a b i op
  | _ => False

end ViveProofs.CoreSyntax.StorageOp.Arrays
