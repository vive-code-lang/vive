-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Header
import ViveProofs.Libraries.BTree.Range.History
import ViveProofs.Libraries.BTree.Range.Clone.Worker
import ViveProofs.Libraries.BTree.Range.One
import ViveProofs.Libraries.BTree.Range.All
import ViveProofs.Libraries.BTree.Range.Both.Worker

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

open FrameOccupancy.Composition

inductive Method where | all | lower | upper | full | front | back | clone
  deriving DecidableEq

namespace Method

def name : Method → String
  | .clone => "btree_range_try_clone"
  | .all => "btree_range_all"
  | .lower => "btree_range_from"
  | .upper => "btree_range_to"
  | .full => "btree_range"
  | .front => "btree_range_next"
  | .back => "btree_range_next_back"

def params (s : Schema rs) (ty : Ty) (op : Method) :=
  Ty.ref s.mapTy :: match op with
    | .clone => [ty,ty]
    | .all => [ty]
    | .lower | .upper => [.ref s.keyTy,.word,ty]
    | .full => [.ref s.keyTy,.word,.ref s.keyTy,.word,ty]
    | .front | .back => [ty,.ref s.pairTy]

def index : Method → Nat
  | .lower | .upper => 3
  | .full => 5
  | _ => 1

def Impl (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) : Method → Type
  | .clone => Clone.Layout p q
  | .all => All.Layout p q
  | .lower => One.Layout p q pr false
  | .upper => One.Layout p q pr true
  | .full => Both.Layout p q pr
  | .front => Reader.Layout p q false
  | .back => Reader.Layout p q true

def read (p : Checked) (q : CheckedProc) (pr : StructuralKeys.Plan) : (op : Method) → Option (Impl p q pr op)
  | .clone => Clone.inspect p q
  | .all => All.inspect p q
  | .lower => One.inspect p q pr false
  | .upper => One.inspect p q pr true
  | .full => Both.inspect p q pr
  | .front => Reader.inspect p q false
  | .back => Reader.inspect p q true

end Method

structure Storage (rs : List Record) (ty : Ty) where
  sideTy : Ty
  range_ : layout rs ty = .product [sideTy,sideTy,.word,.word]
  path : layout rs sideTy = .product [.owner,.word]

def storage (rs : List Record) (ty : Ty) : Option (Storage rs ty) := do
  match cur : layout rs ty with
  | .product [side,back,.word,.word] =>
    if same : side = back then
      match path : layout rs side with
      | .product [.owner,.word] => return ⟨side,by rw [cur,same],path⟩
      | _ => none
    else none
  | _ => none

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) where
  schema : Schema rs
  rangeTy : Ty
  shape : Storage rs rangeTy
  params : q.decl.args.map (·.ty) = op.params schema rangeTy
  worker : op.Impl p q schema.projection

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) : Option (Header rs p q op) := do
  let ts : List Ty := q.decl.args.map (·.ty)
  let some (.ref mapTy) := ts.head? | none
  let s ← Schema.read rs p mapTy
  let ty ← ts[op.index]?
  if eq : ts = op.params s ty then
    return ⟨s,ty,← storage rs ty,eq,← op.read p q s.projection⟩
  none

def reader (op : Method) : Resident.Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => header? rs p q op⟩

def methods : List Method := [.all,.lower,.upper,.full,.front,.back,.clone]

theorem Method.listed (m : Method) : m ∈ methods := by cases m <;> simp [methods]

end Range

end ViveProofs.Libraries.BTree
