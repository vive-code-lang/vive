-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Access
import ViveProofs.CoreSyntax.StorageOp.Args

/-! Owned structural operations require a key type. Borrowed
    comparison uses the order property, which also admits types
    with a projection of selected order fields. -/
namespace ViveProofs.CoreSyntax.StorageOp.Key
open Vive.Core
open Check (OperandScope)
open SystemOp (Typed)

def Value (rs : List Record) (s : OperandScope) (a : String) (i : Nat) :=
  SystemOp.Place s a i ∧ Admits rs .key (s.slot i).ty

def Borrowed (rs : List Record) (s : OperandScope) (kind : Requirements.Property) (a : String) (i : Nat) (t : Ty) :=
  Typed s a (.ref t) i ∧ Admits rs kind t

def Related (rs : List Record) (s : OperandScope) (order : Bool) (dst a b : String) (op : Op) :=
  ∃ i t, Borrowed rs s (if order then .order else .key) a i t ∧
    Args.two (fun out j => Operation.relateRefs (if order then .compare else .equal) out i j)
      (Typed s dst .word) (Typed s b (.ref t)) op

def compare (t : Ty) (out left right : Nat) : Op :=
  if t = .word then .bin .order out (.reg left) (.reg right) else .compareKeys out left right

def Ordered (rs : List Record) (s : OperandScope) (out a b : String) (op : Op) :=
  ∃ i, Value rs s a i ∧ Args.two (fun j d => compare (s.slot i).ty d i j)
    (Typed s b (s.slot i).ty) (Typed s out .word) op

def Meaning (rs : List Record) (s : OperandScope) (ws : List String) (op : Op) :=
  match ws with
  | ["ref.cmp",dst,a,b] => Related rs s true dst a b op
  | ["ref.eq",dst,a,b] => Related rs s false dst a b op
  | ["ref.hash",dst,a] =>
    ∃ i t, Borrowed rs s .key a i t ∧ Args.one (Operation.hashRef · i) (Typed s dst .word) op
  | ["value.hash",dst,a] => Args.two (fun i j => Operation.hash j i) (Value rs s a) (Typed s dst .word) op
  | ["value.eq",a,b] => ∃ i, Value rs s a i ∧ Args.one (ω:=Op)
      (fun j => if (s.slot i).ty = Ty.word ∧ a ≠ b then .cmp .eq (.reg i) (.reg j) else .equal i j)
      (Typed s b (s.slot i).ty) op
  | ["value.cmp",dst,a,b] => Ordered rs s dst a b op
  | _ => False

end ViveProofs.CoreSyntax.StorageOp.Key
