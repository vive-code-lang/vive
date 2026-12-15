-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Cursor.History
import ViveProofs.Libraries.BTree.Mutable.Cursor.Seek
import ViveProofs.Libraries.BTree.Header

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable.Cursor

open FrameOccupancy.Composition

inductive Method where
  | start (back : Bool)
  | seek (back : Bool)
  | next | key | keyWord | cmp | put | close
  deriving DecidableEq

def methods : List Method := [.start false,.start true,.seek false,.seek true,.next,.key,.keyWord,.cmp,.put,.close]
theorem Method.listed (x : Method) : x ∈ methods := by cases x <;> simp [methods]

def Method.name : Method → String
  | .start b => if b then "btree_cursor_last" else "btree_cursor_start"
  | .seek b => if b then "btree_cursor_seek_back" else "btree_cursor_seek"
  | .next => "btree_cursor_next"
  | .key => "btree_visit_key"
  | .keyWord => "btree_visit_key_word"
  | .cmp => "btree_visit_cmp"
  | .put => "btree_visit_close"
  | .close => "btree_cursor_close"

def Method.Impl (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : Method → Type
  | .start b => Start.Layout p q (Range.dir b)
  | .seek b => Seek.Layout p q k (Range.dir b)
  | .next => Next.Layout p q
  | .key => Key.Layout q
  | .keyWord => KeyWord.Layout q
  | .cmp => Cmp.Layout p q k
  | .put => Put.Layout p q
  | .close => Close.Layout q

def Method.read (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : (op : Method) → Option (op.Impl p q k)
  | .start b => Start.inspect p q (Range.dir b)
  | .seek b => Seek.inspect p q k (Range.dir b)
  | .next => Next.inspect p q
  | .key => body? q Key.code 0
  | .keyWord => body? q KeyWord.code 0
  | .cmp => Cmp.inspect p q k
  | .put => Put.inspect p q
  | .close => body? q Close.code 3

def Method.params (s : Schema rs) (cur hold : Ty) : Method → List Ty
  | .start _ => [s.mapTy,cur]
  | .seek _ => [s.mapTy,s.keyTy,.word,cur]
  | .next => [cur,hold,s.valueTy]
  | .key => [.ref hold,.ref s.keyTy]
  | .keyWord => [hold,.word]
  | .cmp => [hold,s.keyTy,.word]
  | .put => [hold,s.valueTy,cur]
  | .close => [cur,s.mapTy]

def Method.hasTicket : Method → Bool
  | .start _ | .seek _ | .close => false
  | _ => true

private def types (rs : List Record) (op : Method) (xs : List Ty) : Option (Ty × Ty) :=
  match op,xs with
  | .start _,[_,cur] | .seek _,[_,_,_,cur] | .close,[cur,_] => some (cur,.word)
  | .next,[cur,t,_] | .put,[t,_,cur] => some (cur,t)
  | .key,[.ref t,_] | .cmp,[t,_,_] | .keyWord,[t,_] => do
    let .product [cur,.word,_] := layout rs t | none
    return (cur,t)
  | _,_ => none

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) where
  schema : Schema rs
  cur : Ty
  hold : Ty
  cursor_ : layout rs cur = .product [schema.mapTy,.owner,.word,.word]
  ticket_ : op.hasTicket → layout rs hold = .product [cur,.word,schema.keyTy]
  params : q.decl.args.map (·.ty) = op.params schema cur hold
  worker : op.Impl p q schema.projection

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) : Option (Header rs p q op) := do
  let ts := q.decl.args.map (·.ty)
  let (cur,hold) ← types rs op ts
  let .product [map,_,_,_] := layout rs cur | none
  let s ← Schema.read rs p map
  if h : layout rs cur = .product [s.mapTy,.owner,.word,.word] then
    if v : op.hasTicket → layout rs hold = .product [cur,.word,s.keyTy] then
      if e : ts = op.params s cur hold then
        return ⟨s,cur,hold,h,v,e,← op.read p q s.projection⟩
  none

def reader (op : Method) : Resident.Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => header? rs p q op⟩

end Mutable.Cursor

end ViveProofs.Libraries.BTree
