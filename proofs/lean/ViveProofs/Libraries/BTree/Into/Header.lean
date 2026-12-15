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

inductive Method where | init | length | open_ | count | front | back | free | reuse | drop | clear | clearReuse
  | direct (set : Bool) | releaseMap
  deriving DecidableEq

def methods : List Method := [.init,.length,.open_,.count,.front,.back,.free,.reuse,.drop,.clear,.clearReuse,
  .direct false,.direct true,.releaseMap]

theorem Method.listed (m : Method) : m ∈ methods := by cases m <;> simp [methods]

namespace Method

def name : Method → String
  | .init => "btree_init"
  | .length => "btree_len"
  | .open_ => "btree_into_iter"
  | .count => "btree_into_len"
  | .front => "btree_into_next"
  | .back => "btree_into_next_back"
  | .free => "btree_into_release_empty"
  | .reuse => "btree_into_reuse_empty"
  | .drop => "btree_into_drop"
  | .clear => "btree_clear"
  | .clearReuse => "btree_clear_reuse"
  | .direct set => if set then "btree_set_drop" else "btree_drop"
  | .releaseMap => "btree_release_empty"

def Impl (p : Checked) (q : CheckedProc) : Method → Type
  | .init => Vacancy.Init.Layout p q
  | .length => PLift (Body q Length.code 1)
  | .open_ => PLift (Open.Layout q)
  | .count => PLift (Body q Length.code 1)
  | .front => Reader.Layout p q false
  | .back => Reader.Layout p q true
  | .free => PLift (Body q Empty.code 7)
  | .reuse => PLift (Body q Reuse.code 12)
  | .drop => Drop.Layout p q
  | .clear => Clear.Layout p q
  | .clearReuse => ClearReuse.Layout p q
  | .direct _ => PLift (Body q Drop.direct 0)
  | .releaseMap => PLift (Body q Empty.mapCode 8)

def read (p : Checked) (q : CheckedProc) : (op : Method) → Option (Impl p q op)
  | .init => Vacancy.Init.inspect p q
  | .length => body? q Length.code 1
  | .open_ => Open.inspect q
  | .count => body? q Length.code 1
  | .front => Reader.inspect p q false
  | .back => Reader.inspect p q true
  | .free => body? q Empty.code 7
  | .reuse => body? q Reuse.code 12
  | .drop => Drop.inspect p q
  | .clear => Clear.inspect p q
  | .clearReuse => ClearReuse.inspect p q
  | .direct _ => body? q Drop.direct 0
  | .releaseMap => body? q Empty.mapCode 8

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
  | .length,[.ref map,.word] => element rs map true
  | .open_,[map,iter] | .reuse,[iter,map] => fromMap rs map iter
  | .count,[.ref iter,.word] => element rs iter false
  | .front,[iter,pair] | .back,[iter,pair] => if element rs iter false == some pair then some pair else none
  | .drop,[iter] | .free,[iter] => element rs iter false
  | .clear,[map] | .clearReuse,[map] | .direct false,[map] | .releaseMap,[map] => element rs map true
  | .direct true,[set] => do
    let .product [map] := layout rs set | none
    let pair ← element rs map true
    let .product [_,.word] := layout rs pair | none
    return pair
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
