-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Method
import ViveProofs.Libraries.BTree.Header

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort FrameOccupancy.Composition

def Method.isSet : Method → Bool | .set _ | .replace => true | _ => false

def hasShape (op : Method) (rs : List Record) (s : Schema rs) (root : Ty) (args : List Ty) : Bool :=
  match op,args with
  | .map .strict,[a,k,v] | .map .put,[a,k,v] | .map .absent,[a,k,v,.word] => a==root && k==s.keyTy && v==s.valueTy
  | .set false,[a,k] | .set true,[a,k,.word] => a==root && k==s.keyTy
  | .replace,[a,k,t] => a==root && k==s.keyTy && layout rs t == .choice [[],[k]]
  | .vacant,[b,v,a] => a==root && v==s.valueTy && layout rs b == .product [a,.word,.word,s.keyTy]
  | _,_ => false

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) where
  schema : Schema rs
  root : Ty
  receiver : schema.Receiver op.isSet root
  params : hasShape op rs schema root (q.decl.args.map (·.ty))
  worker : op.Impl p q schema.projection

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) : Option (Header rs p q op) := do
  let ts := q.decl.args.map (·.ty)
  let t ← ts[if op=.vacant then 2 else 0]?
  let s ← Schema.receiver? rs p op.isSet t
  if eq : hasShape op rs s.val t ts then
    return ⟨s.val,t,s.property,eq,← op.read p q s.val.projection⟩
  none

def reader (op : Method) : Resident.Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => header? rs p q op⟩

end ViveProofs.Libraries.BTree.Insert
