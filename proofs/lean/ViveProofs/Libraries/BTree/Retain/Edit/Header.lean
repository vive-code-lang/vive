-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Header
import ViveProofs.Libraries.BTree.Retain.Edit.Keep
import ViveProofs.Libraries.BTree.Retain.Edit.Remove

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain.Edit

open FrameOccupancy.Composition

inductive Method where
  | next | key | keep | remove
  deriving DecidableEq

def methods : List Method := [.next,.key,.keep,.remove]
theorem Method.listed (x : Method) : x ∈ methods := by cases x <;> simp [methods]

def Method.name : Method → String
  | .next => "btree_retain_next"
  | .key => "btree_retain_key"
  | .keep => "btree_retain_keep"
  | .remove => "btree_retain_remove"

def Method.Impl (p : Checked) (q : CheckedProc) : Method → Type
  | .next => Next.Layout p q
  | .key => Key.Layout q
  | .keep => Keep.Layout p q
  | .remove => Remove.Layout q

def Method.read (p : Checked) (q : CheckedProc) : (op : Method) → Option (op.Impl p q)
  | .next => Next.inspect p q
  | .key => body? q Key.code 0
  | .keep => Keep.inspect p q
  | .remove => Remove.inspect q

def Method.params (s : Schema rs) (scan item : Ty) : Method → List Ty
  | .next => [scan,item,s.valueTy]
  | .key => [.ref item,.ref s.keyTy]
  | .keep => [item,s.valueTy,scan]
  | .remove => [item,s.keyTy,scan]

private def types (op : Method) (ts : List Ty) : Option (Ty × Ty) :=
  match op,ts with
  | .next,[c,t,_] | .keep,[t,_,c] | .remove,[t,_,c] => some (c,t)
  | .key,[.ref t,_] => some (.word,t)
  | _,_ => none

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) where
  schema : Schema rs
  cur : Ty
  scanTy : Ty
  item : Ty
  cursor_ : layout rs cur = .product [schema.mapTy,.owner,.word,.word]
  state_ : op ≠ .key → layout rs scanTy = .product [cur,.word,.word]
  ticket_ : layout rs item = .product [cur,.word,.word,.word,schema.keyTy]
  params : q.decl.args.map (·.ty) = op.params schema scanTy item
  worker : op.Impl p q

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) : Option (Header rs p q op) := do
  let ts := q.decl.args.map (·.ty)
  let (scanTy,item) ← types op ts
  let .product [cur,_,_,_,_] := layout rs item | none
  let .product [map,_,_,_] := layout rs cur | none
  let s ← Schema.read rs p map
  if a : layout rs cur = .product [s.mapTy,.owner,.word,.word] ∧ (op ≠ .key → layout rs scanTy = .product [cur,.word,.word]) then
    if b : layout rs item = .product [cur,.word,.word,.word,s.keyTy] ∧ ts = op.params s scanTy item then
      return ⟨s,cur,scanTy,item,a.1,a.2,b.1,b.2,← op.read p q⟩
  none

def reader (op : Method) : Resident.Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => header? rs p q op⟩

end Retain.Edit

end ViveProofs.Libraries.BTree
