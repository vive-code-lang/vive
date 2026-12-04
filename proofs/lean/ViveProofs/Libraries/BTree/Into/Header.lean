-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Header
import ViveProofs.Libraries.BTree.Into.ClearReuse
import ViveProofs.Libraries.BTree.Into.Clear
import ViveProofs.Libraries.BTree.Vacancy.Init

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

open FrameOccupancy.Composition

inductive Method where | init | length | readLen | open_ | count | front | back | free | reuse | drop | clear | clearReuse
  deriving DecidableEq

def methods : List Method := [.init,.length,.readLen,.open_,.count,.front,.back,.free,.reuse,.drop,.clear,.clearReuse]

theorem Method.listed (m : Method) : m ∈ methods := by cases m <;> simp [methods]

namespace Method

def name : Method → String
  | .init => "btree_init"
  | .length => "btree_len"
  | .readLen => "btree_read_len"
  | .open_ => "btree_into_iter"
  | .count => "btree_into_len"
  | .front => "btree_into_next"
  | .back => "btree_into_next_back"
  | .free => "btree_into_release_empty"
  | .reuse => "btree_into_reuse_empty"
  | .drop => "btree_into_drop"
  | .clear => "btree_clear"
  | .clearReuse => "btree_clear_reuse"

def Impl (p : Checked) (q : CheckedProc) : Method → Type
  | .init => Vacancy.Init.Layout p q
  | .length => PLift (Body q Length.code 1)
  | .readLen => Length.Layout p q
  | .open_ => PLift (Body q Open.code 12)
  | .count => PLift (Body q Length.code 1)
  | .front => Reader.Layout p q false
  | .back => Reader.Layout p q true
  | .free => PLift (Body q Empty.code 7)
  | .reuse => PLift (Body q Reuse.code 12)
  | .drop => Drop.Layout p q
  | .clear => Clear.Layout p q
  | .clearReuse => ClearReuse.Layout p q

def read (p : Checked) (q : CheckedProc) : (op : Method) → Option (Impl p q op)
  | .init => Vacancy.Init.inspect p q
  | .length => body? q Length.code 1
  | .readLen => Length.inspect p q
  | .open_ => body? q Open.code 12
  | .count => body? q Length.code 1
  | .front => Reader.inspect p q false
  | .back => Reader.inspect p q true
  | .free => body? q Empty.code 7
  | .reuse => body? q Reuse.code 12
  | .drop => Drop.inspect p q
  | .clear => Clear.inspect p q
  | .clearReuse => ClearReuse.inspect p q

end Method

def element (rs : List Record) (ty : Ty) (tree : Bool) : Option Ty :=
  match layout rs ty with
  | .product [.owner,.slots pair,.owner,.word,.word,.word,.word] => if tree then none else some pair
  | .product [.owner,.slots pair,.owner,.word,.word,.word,.word,.word] => if tree then some pair else none
  | _ => none

def fromMap (rs : List Record) (map iter : Ty) : Option Ty := do
  let pair ← element rs map true
  guard (element rs iter false == some pair)
  return pair

def signature (rs : List Record) : Method → List Ty → Option Ty
  | .init,[map,.word] => element rs map true
  | .length,[.ref map,.word] | .readLen,[.ref map,.word] => element rs map true
  | .open_,[map,iter] | .reuse,[iter,map] => fromMap rs map iter
  | .count,[.ref iter,.word] => element rs iter false
  | .front,[iter,pair] | .back,[iter,pair] => if element rs iter false == some pair then some pair else none
  | .drop,[iter] | .free,[iter] => element rs iter false
  | .clear,[map] | .clearReuse,[map] => element rs map true
  | _,_ => none

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) where
  pairTy : Ty
  keyTy : Ty
  payload : Ty
  params : signature rs op (q.decl.args.map (·.ty)) = some pairTy
  pair_ : layout rs pairTy = .product [keyTy,payload]
  worker : op.Impl p q

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) : Option (Header rs p q op) := do
  match params : signature rs op (q.decl.args.map (·.ty)) with
  | none => none
  | some pair =>
    match eq : layout rs pair with
    | .product [k,val] => return ⟨pair,k,val,params,eq,← op.read p q⟩
    | _ => none

def reader (op : Method) : Resident.Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => header? rs p q op⟩

end Into

end ViveProofs.Libraries.BTree
