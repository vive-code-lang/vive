-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Inspect
import ViveProofs.Libraries.BTree.Mutable.Open
import ViveProofs.Libraries.BTree.Mutable.Reader
import ViveProofs.Libraries.BTree.Mutable.Put
import ViveProofs.Libraries.BTree.Range.Header

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

open FrameOccupancy.Composition

inductive Method where | all | values | entire | front | back | put | len | key | close deriving DecidableEq

def methods : List Method := [.all,.values,.entire,.front,.back,.put,.len,.key,.close]
theorem Method.listed (x : Method) : x ∈ methods := by cases x <;> simp [methods]

def Method.name : Method → String
  | .all => "btree_iter_mut"
  | .values => "btree_values_mut"
  | .entire => "btree_range_mut_all"
  | .front => "btree_iter_mut_next"
  | .back => "btree_iter_mut_next_back"
  | .put => "btree_iter_mut_put"
  | .len => "btree_iter_mut_len"
  | .key => "btree_iter_mut_key"
  | .close => "btree_iter_mut_close"

def Method.Impl (p : Checked) (q : CheckedProc) : Method → Type
  | .all => Open.Layout p q
  | .values => Open.Layout p q
  | .entire => Open.Layout p q
  | .front => Reader.Layout p q false
  | .back => Reader.Layout p q true
  | .put => Put.Layout p q
  | .len => Length.Layout p q
  | .key => Key.Layout p q
  | .close => Close.Layout p q

def Method.read (p : Checked) (q : CheckedProc) : (op : Method) → Option (op.Impl p q)
  | .all => Open.inspect p q
  | .values => Open.inspect p q
  | .entire => Open.inspect p q
  | .front => Reader.inspect p q false
  | .back => Reader.inspect p q true
  | .put => Put.inspect p q
  | .len => Length.inspect p q
  | .key => Key.inspect p q
  | .close => Close.inspect p q

def Method.params (s : Schema rs) (it ticket : Ty) : Method → List Ty
  | .all => [s.mapTy,it]
  | .values => [s.mapTy,it]
  | .entire => [s.mapTy,it]
  | .front => [it,ticket,s.valueTy]
  | .back => [it,ticket,s.valueTy]
  | .put => [ticket,s.valueTy,it]
  | .len => [.ref it,.word]
  | .key => [.ref ticket,.ref s.keyTy]
  | .close => [it,s.mapTy]

def Method.part : Method → Bool
  | .front | .back | .key | .put => true
  | _ => false

def sizes (op : Method) (xs : List Ty) : Option (Ty × Ty) :=
  match op,xs with
  | .all,[_,i] | .values,[_,i] | .entire,[_,i] | .close,[i,_] | .len,[.ref i,_] => some (i,.word)
  | .front,[i,t,_] | .back,[i,t,_] | .put,[t,_,i] => some (i,t)
  | .key,[.ref t,_] => some (.word,t)
  | _,_ => none

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) where
  schema : Schema rs
  it : Ty
  pos : Ty
  ticket : Ty
  paths : Range.Storage rs pos
  iterator_ : op ≠ .key → layout rs it = .product [schema.mapTy,pos,.word]
  part_ : op.part → layout rs ticket = .product [schema.mapTy,pos,.word,.word,schema.keyTy]
  params : q.decl.args.map (·.ty) = op.params schema it ticket
  worker : op.Impl p q

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) : Option (Header rs p q op) := do
  let ts := q.decl.args.map (·.ty)
  let (it,ticket) ← sizes op ts
  -- The key accessor receives only the entry. Both owners start with
  -- the same map, paths and count. Check each concrete shape below.
  let .product (mapTy::pos::.word::_) := layout rs (if op = .key then ticket else it) | none
  let s ← Schema.read rs p mapTy
  if h : op ≠ .key → layout rs it = .product [s.mapTy,pos,.word] then
    if l : op.part → layout rs ticket = .product [s.mapTy,pos,.word,.word,s.keyTy] then
      if e : ts = op.params s it ticket then
        return ⟨s,it,pos,ticket,← Range.storage rs pos,h,l,e,← op.read p q⟩
  none

def reader (op : Method) : Resident.Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => header? rs p q op⟩

end Mutable

end ViveProofs.Libraries.BTree
