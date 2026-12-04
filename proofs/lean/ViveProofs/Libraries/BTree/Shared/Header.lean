-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Method

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

open FrameOccupancy.Composition

def Mode.onSet : Mode → Bool
  | .range_ | .iter .set => true
  | _ => false

def Mode.elem (mode : Mode) (s : Schema rs) : Ty := match mode with
  | .iter .map => s.pairTy
  | .iter .values => s.valueTy
  | _ => s.keyTy

def Op.index : Op → Nat
  | .range_ r => r.index
  | _ => 1

def Op.params (k : Op) (s : Schema rs) (src cursor : Ty) : List Ty :=
  Ty.ref src :: match k with
    | .range_ .all | .iter _ .new => [cursor]
    | .range_ .full => [.ref s.keyTy,.word,.ref s.keyTy,.word,cursor]
    | .range_ .upper | .range_ .lower => [.ref s.keyTy,.word,cursor]
    | .iter _ .count => [cursor,.word]
    | .iter _ .clone | .range_ .clone => [cursor,cursor]
    | _ => [cursor,.ref (k.mode.elem s)]

def sizedType (rs : List Record) (ty : Ty) :=
  match layout rs ty with
  | .product [inner,.word] => some inner
  | _ => none

def rangeType (rs : List Record) (mode : Mode) (cursor : Ty) :=
  match mode,layout rs cursor with
  | .iter .map,_ => sizedType rs cursor
  | .iter _,.product [inner] => sizedType rs inner
  | .range_,.product [inner] => some inner
  | _,_ => none

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Op) where
  schema : Schema rs
  rootTy : Ty
  cursorTy : Ty
  receiver : schema.Receiver op.mode.onSet rootTy
  inner : Ty
  nested : rangeType rs op.mode cursorTy = some inner
  shape : Range.Storage rs inner
  params : q.decl.args.map (·.ty) = op.params schema rootTy cursorTy
  worker : op.Impl p q schema.projection

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (op : Op) : Option (Header rs p q op) := do
  let ts : List Ty := q.decl.args.map (·.ty)
  let some (.ref root) := ts.head? | none
  let s ← Schema.receiver? rs p op.mode.onSet root
  let cursor ← ts[op.index]?
  if eq : ts = op.params s.val root cursor then
    match sh : rangeType rs op.mode cursor with
    | some ty => return ⟨s.val,root,cursor,s.property,ty,sh,← Range.storage rs ty,eq,← op.read p q s.val.projection⟩
    | none => none
  else none

def reader (op : Op) : Resident.Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => header? rs p q op⟩

end Shared

end ViveProofs.Libraries.BTree
