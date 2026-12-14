-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.History
import ViveProofs.Libraries.BTree.Algebra.Clone.Worker
import ViveProofs.Libraries.BTree.Algebra.Hint.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

open FrameOccupancy.Composition

inductive Method where | open_ (kind : Kind) | next | size | clone deriving DecidableEq

def methods : List Method := [.open_ .union,.open_ .intersection,.open_ .difference,.open_ .symmetric,.next,.size,.clone]
theorem Method.listed (x : Method) : x ∈ methods := by
  cases x with
  | open_ k => cases k <;> simp [methods]
  | _ => simp [methods]

def Method.name : Method → String
  | .open_ .union => "btree_set_union"
  | .open_ .intersection => "btree_set_intersection"
  | .open_ .difference => "btree_set_difference"
  | .open_ .symmetric => "btree_set_symmetric_difference"
  | .next => "btree_set_algebra_next"
  | .size => "btree_set_algebra_size_hint"
  | .clone => "btree_set_algebra_try_clone"

def Method.Impl (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Method → Type
  | .open_ k => Create.Public.Layout p q k key
  | .next => Next.Layout p q key
  | .size => PLift (Hint.Layout q)
  | .clone => Clone.Layout p q key

def Method.read (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : (op : Method) → Option (op.Impl p q key)
  | .open_ k => Create.Public.inspect p q k key
  | .next => Next.inspect p q key
  | .size => body? q Hint.code 11
  | .clone => Clone.inspect p q key

def cursorShape (rs : List Record) (ty : Ty) :=
  match layout rs ty with
  | .product [a,b,.word,.word,.word] =>
    a == b && match layout rs a with
      | .product [inner] => match layout rs inner with
        | .product [path,.word,.word] => match layout rs path with
          | .product [.owner,.word] => true
          | _ => false
        | _ => false
      | _ => false
  | _ => false

def Method.params (op : Method) (src cur key : Ty) : List Ty :=
  [.ref src,.ref src,cur] ++ match op with
    | .open_ _ => []
    | .next => [.ref key]
    | .size => [.word,.word]
    | .clone => [cur]

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) where
  schema : Schema rs
  setTy : Ty
  receiver : schema.Receiver true setTy
  cursorTy : Ty
  cursor : cursorShape rs cursorTy
  params : q.decl.args.map (·.ty) = op.params setTy cursorTy schema.keyTy
  worker : op.Impl p q schema.projection

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) : Option (Header rs p q op) := do
  let ts : List Ty := q.decl.args.map (·.ty)
  let some (.ref root) := ts.head? | none
  let s ← Schema.receiver? rs p true root
  let ty ← ts[2]?
  if eq : ts = op.params root ty s.val.keyTy ∧ cursorShape rs ty then
    return ⟨s.val,root,s.property,ty,eq.2,eq.1,← op.read p q s.val.projection⟩
  else none

def reader (op : Method) : Resident.Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => header? rs p q op⟩

end Algebra

end ViveProofs.Libraries.BTree
