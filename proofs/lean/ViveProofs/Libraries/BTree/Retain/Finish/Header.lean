-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Finish.Worker
import ViveProofs.Libraries.BTree.Retain.Finish.Storage

namespace ViveProofs.Libraries.BTree.Retain.Finish

open Vive.Core Reference Library IndexedSort FrameOccupancy.Composition

def name (set : Bool) := if set then "btree_set_retain_finish" else "btree_retain_finish"

def Impl (p : Checked) (q : CheckedProc) : Bool → Type
  | false => Layout p q
  | true => Set.Layout p q

def read (p : Checked) (q : CheckedProc) : (set : Bool) → Option (Impl p q set)
  | false => inspect p q
  | true => Set.inspect p q

theorem finish (set : Bool) (body : Impl p q set) (tree : Valid v) (pos : Traversal.Current v 0 t k) (room : Enough v f k) :
    Produces p pol (Machine.frame q (args set v f k t)) m (post set v f k t m) := by
  cases set
  · exact worker body tree pos room
  · exact Set.worker body tree pos room

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (set : Bool) where
  schema : Schema rs
  receiver : Ty
  scanTy : Ty
  inner : Ty
  cur : Ty
  result : schema.Receiver set receiver
  wrapped : unwrap rs set scanTy = some inner
  scan_ : layout rs inner = .product [cur,.word,.word]
  cursor_ : layout rs cur = .product [schema.mapTy,.owner,.word,.word]
  params : q.decl.args.map (·.ty) = [scanTy,receiver]
  worker : Impl p q set

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (set : Bool) : Option (Header rs p q set) := do
  let ts := q.decl.args.map (·.ty)
  let [input,out] := ts | none
  let s ← Schema.receiver? rs p set out
  let inner ← unwrap rs set input
  let .product [cur,_,_] := layout rs inner | none
  if a : unwrap rs set input = some inner ∧ layout rs inner = .product [cur,.word,.word] then
    if b : layout rs cur = .product [s.val.mapTy,.owner,.word,.word] ∧ ts = [input,out] then
      return ⟨s.val,out,input,inner,cur,s.property,a.1,a.2,b.1,b.2,← read p q set⟩
  none

def reader (set : Bool) : Resident.Reader :=
  ⟨name set,fun rs p q => Header rs p q set,fun rs p q => header? rs p q set⟩

end ViveProofs.Libraries.BTree.Retain.Finish
