-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Header
import ViveProofs.Libraries.BTree.Retain.Open
import ViveProofs.Libraries.BTree.Retain.Key
import ViveProofs.Libraries.BTree.Retain.Keep
import ViveProofs.Libraries.BTree.Retain.Take

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain

open FrameOccupancy.Composition

inductive Method where
  | start | next | key | keep | remove
  deriving DecidableEq

def methods : List Method := [.start,.next,.key,.keep,.remove]
theorem Method.listed (x : Method) : x ∈ methods := by cases x <;> simp [methods]

def Method.name (set : Bool) (op : Method) : String :=
  let root := if set then "btree_set_retain" else "btree_retain"
  let step := root ++ (if set then "_" else "_read_")
  match op with
  | .start => root
  | .next => step ++ "next"
  | .key => step ++ "key"
  | .keep => step ++ "keep"
  | .remove => step ++ (if set then "remove" else "take")

def Method.Impl (p : Checked) (q : CheckedProc) : Bool → Method → Type
  | false,.start => Open.Layout p q
  | false,.next => Read.Layout p q
  | false,.key => Key.Layout q
  | false,.keep => Keep.Layout q
  | false,.remove => Take.Layout q
  | true,.start => Open.Set.Layout p q
  | true,.next => Read.Set.Layout p q
  | true,.key => Key.Set.Layout p q
  | true,.keep => Keep.Set.Layout p q
  | true,.remove => Take.Set.Layout p q

def Method.read (p : Checked) (q : CheckedProc) : (set : Bool) → (op : Method) → Option (op.Impl p q set)
  | false,.start => Open.inspect p q
  | false,.next => Read.inspect p q
  | false,.key => Key.inspect q
  | false,.keep => Keep.inspect q
  | false,.remove => Take.inspect q
  | true,.start => Open.Set.inspect p q
  | true,.next => Read.Set.inspect p q
  | true,.key => Key.Set.inspect p q
  | true,.keep => Keep.Set.inspect p q
  | true,.remove => Take.Set.inspect p q

def Method.params (s : Schema rs) (set : Bool) (scan item : Ty) : Method → List Ty
  | .start | .keep => [item,scan]
  | .next => [scan,item]
  | .key => [.ref item,.ref s.keyTy]
  | .remove => [item,if set then s.keyTy else s.pairTy,scan]

def unwrap (rs : List Record) (set : Bool) (ty : Ty) : Option Ty :=
  if set then match layout rs ty with | .product [x] => some x | _ => none else some ty

private def types (op : Method) (ts : List Ty) : Option (Ty × Ty) :=
  match op,ts with
  | .start,[t,c] | .keep,[t,c] | .next,[c,t] | .remove,[t,_,c] => some (c,t)
  | .key,[.ref t,_] => some (.word,t)
  | _,_ => none

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (set : Bool) (op : Method) where
  schema : Schema rs
  cur : Ty
  inner : Ty
  scanTy : Ty
  item : Ty
  child : Ty
  cursor_ : layout rs cur = .product [schema.mapTy,.owner,.word,.word]
  state_ : layout rs inner = .product [cur,.word,.word]
  value : set → schema.valueTy = .word
  scan_ : op ≠ .key → unwrap rs set scanTy = some inner
  wrapped : unwrap rs set item = some child
  content : if op = .start then child = schema.mapTy else layout rs child = .product [inner,.word]
  params : q.decl.args.map (·.ty) = op.params schema set scanTy item
  worker : op.Impl p q set

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (set : Bool) (op : Method) : Option (Header rs p q set op) := do
  let ts := q.decl.args.map (·.ty)
  let (scanTy,item) ← types op ts
  let child ← unwrap rs set item
  let inner ← if op = .key then
      match layout rs child with | .product [s,_] => some s | _ => none
    else unwrap rs set scanTy
  let .product [cur,_,_] := layout rs inner | none
  let .product [map,_,_,_] := layout rs cur | none
  let s ← Schema.read rs p map
  if a : layout rs cur = .product [s.mapTy,.owner,.word,.word] ∧ layout rs inner = .product [cur,.word,.word] then
    if b : (set → s.valueTy = .word) ∧ (op ≠ .key → unwrap rs set scanTy = some inner) then
      if c : unwrap rs set item = some child ∧ (if op = .start then child = s.mapTy else layout rs child = .product [inner,.word]) then
        if d : ts = op.params s set scanTy item then
          return ⟨s,cur,inner,scanTy,item,child,a.1,a.2,b.1,b.2,c.1,c.2,d,← op.read p q set⟩
  none

def reader (set : Bool) (op : Method) : Resident.Reader :=
  ⟨op.name set,fun rs p q => Header rs p q set op,fun rs p q => header? rs p q set op⟩

end Retain

end ViveProofs.Libraries.BTree
