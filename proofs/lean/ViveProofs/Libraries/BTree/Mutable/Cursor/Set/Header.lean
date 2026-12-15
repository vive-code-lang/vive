-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Cursor.Set.History
import ViveProofs.Libraries.BTree.Mutable.Cursor.Set.Open
import ViveProofs.Libraries.BTree.Header

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable.Cursor.Set

open FrameOccupancy.Composition

inductive Method where | start | bound | next | put | close deriving DecidableEq

def methods : List Method := [.start,.bound,.next,.put,.close]
theorem Method.listed (x : Method) : x ∈ methods := by cases x <;> simp [methods]

def Method.name : Method → String
  | .start => "btree_set_cursor"
  | .bound => "btree_set_cursor_bound"
  | .next => "btree_set_cursor_next"
  | .put => "btree_set_visit_close"
  | .close => "btree_set_cursor_close"

def Method.Impl (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : Method → Type
  | .start => Open.Layout p q k false
  | .bound => Open.Layout p q k true
  | .next => Next.Layout p q
  | .put => Put.Layout p q
  | .close => Close.Layout p q

def Method.read (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : (op : Method) → Option (op.Impl p q k)
  | .start => Open.inspect p q k false
  | .bound => Open.inspect p q k true
  | .next => Next.inspect p q
  | .put => Put.inspect p q
  | .close => Close.inspect p q

def Method.params (s : Schema rs) (cur other : Ty) : Method → List Ty
  | .start => [other,.word,cur]
  | .bound => [other,s.keyTy,.word,.word,cur]
  | .next | .close => [cur,other]
  | .put => [other,cur]

private def types (op : Method) (ts : List Ty) : Option (Ty × Ty) :=
  match op,ts with
  | .start,[other,_,cur] | .bound,[other,_,_,_,cur] | .put,[other,cur] => some (cur,other)
  | .next,[cur,other] | .close,[cur,other] => some (cur,other)
  | _,_ => none

abbrev Method.content (s : Schema rs) (cur child : Ty) (op : Method) :=
  if op = .put ∨ op = .next then layout rs child = .product [cur,.word,s.keyTy] else child = s.mapTy

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) where
  schema : Schema rs
  cur : Ty
  other : Ty
  inner : Ty
  child : Ty
  curWrap : layout rs cur = .product [inner]
  otherWrap : layout rs other = .product [child]
  cursor_ : layout rs inner = .product [schema.mapTy,.owner,.word,.word]
  value : schema.valueTy = .word
  content : op.content schema inner child
  params : q.decl.args.map (·.ty) = op.params schema cur other
  worker : op.Impl p q schema.projection

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) : Option (Header rs p q op) := do
  let ts := q.decl.args.map (·.ty)
  let (cur,other) ← types op ts
  let .product [inner] := layout rs cur | none
  let .product [child] := layout rs other | none
  let .product [map,_,_,_] := layout rs inner | none
  let s ← Schema.read rs p map
  if a : layout rs cur = .product [inner] ∧ layout rs other = .product [child] then
    if b : layout rs inner = .product [s.mapTy,.owner,.word,.word] ∧ s.valueTy = .word then
      if c : op.content s inner child ∧ ts = op.params s cur other then
        return ⟨s,cur,other,inner,child,a.1,a.2,b.1,b.2,c.1,c.2,← op.read p q s.projection⟩
  none

def reader (op : Method) : Resident.Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => header? rs p q op⟩

end Mutable.Cursor.Set

end ViveProofs.Libraries.BTree
