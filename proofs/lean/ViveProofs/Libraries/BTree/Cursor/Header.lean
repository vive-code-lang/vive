-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Header
import ViveProofs.Libraries.BTree.Cursor.History
import ViveProofs.Libraries.BTree.Cursor.Peek
import ViveProofs.Libraries.BTree.Cursor.Clone

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Cursor

open Traversal

open FrameOccupancy.Composition

inductive Method where | start | seek | peek | next | empty | clone
  deriving DecidableEq

namespace Method

def name : Method → String
  | .start => "btree_read_start"
  | .seek => "btree_read_from"
  | .peek => "btree_read_peek"
  | .next => "btree_read_next"
  | .empty => "btree_read_empty"
  | .clone => "btree_read_try_clone"

def params (s : Schema rs) (ty : Ty) (op : Method) :=
  Ty.ref s.mapTy :: match op with
    | .start => [.word,ty]
    | .seek => [.ref s.keyTy,.word,.word,ty]
    | .peek | .next => [ty,.ref s.pairTy]
    | .empty => [ty]
    | .clone => [ty,ty]

def index : Method → Nat
  | .start => 2
  | .seek => 4
  | _ => 1

def Impl (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) : Method → Type
  | .start => Open.Layout p q pr false
  | .seek => Open.Layout p q pr true
  | .peek => Peek.Layout p q
  | .next => Next.Layout p q
  | .empty => Empty.Layout p q
  | .clone => Clone.Layout p q

def read (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) : (op : Method) → Option (Impl p q pr op)
  | .start => Open.inspect p q pr false
  | .seek => Open.inspect p q pr true
  | .peek => Peek.inspect p q
  | .next => Next.inspect p q
  | .empty => Empty.inspect p q
  | .clone => Clone.inspect p q

end Method

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) where
  schema : Schema rs
  cursorTy : Ty
  sideTy : Ty
  cursor : layout rs cursorTy = .product [sideTy,.word,.word]
  path : layout rs sideTy = .product [.owner,.word]
  params : q.decl.args.map (·.ty) = op.params schema cursorTy
  worker : op.Impl p q schema.projection

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) : Option (Header rs p q op) := do
  let ts : List Ty := q.decl.args.map (·.ty)
  let some (.ref mapTy) := ts.head? | none
  let s ← Schema.read rs p mapTy
  let ty ← ts[op.index]?
  match cur : layout rs ty with
  | .product [side,.word,.word] =>
    match path : layout rs side with
    | .product [.owner,.word] =>
      if eq : ts = op.params s ty then
        return ⟨s,ty,side,cur,path,eq,← op.read p q s.projection⟩
      none
    | _ => none
  | _ => none

def reader (op : Method) : Resident.Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => header? rs p q op⟩

def methods : List Method := [.start,.seek,.peek,.next,.empty,.clone]

theorem Method.listed (m : Method) : m ∈ methods := by cases m <;> simp [methods]

end Cursor

end ViveProofs.Libraries.BTree
