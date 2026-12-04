-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Header
import ViveProofs.Libraries.BTree.Into.Projection.Methods

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

namespace Projection

open FrameOccupancy.Composition

def unwrap (rs : List Record) (ty : Ty) : Option Ty :=
  match layout rs ty with
  | .product [t] => some t
  | _ => none

def pair (rs : List Record) (ty : Ty) (tree : Bool) : Option Ty := do
  element rs (← unwrap rs ty) tree

def prepare (rs : List Record) (set : Bool) (tree iter : Ty) : Option Ty := do
  let src ← if set then unwrap rs tree else some tree
  fromMap rs src (← unwrap rs iter)

def signature (rs : List Record) : Method → List Ty → Option Ty
  | .create mode,[map,iter] => prepare rs (decide (mode = .set)) map iter
  | .recycle,[iter,map] => prepare rs true map iter
  | .count _,[.ref iter,.word] => pair rs iter false
  | .release _,[iter] | .drop _,[iter] => pair rs iter false
  | .pairs,[outer,iter] => if unwrap rs outer == some iter then element rs iter false else none
  | .next mode _,[iter,item] => do
    let whole ← pair rs iter false
    let .product [k,v] := layout rs whole | none
    guard (item == if mode.values_ then v else k)
    return whole
  | .makeSet,[set,.word] | .clearSet,[set] | .reuseSet,[set] => pair rs set true
  | .lenSet,[.ref set,.word] | .readSet,[.ref set,.word] | .empty_ true,[.ref set,.word] => pair rs set true
  | .empty_ false,[.ref map,.word] => element rs map true
  | _,_ => none

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) where
  pairTy : Ty
  keyTy : Ty
  payload : Ty
  params : signature rs op (q.decl.args.map (·.ty)) = some pairTy
  pair_ : layout rs pairTy = .product [keyTy,payload]
  unit_ : op.isSet → payload = .word
  worker : op.Impl p q

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (op : Method) : Option (Header rs p q op) := do
  match params : signature rs op (q.decl.args.map (·.ty)) with
  | none => none
  | some pair =>
    match eq : layout rs pair with
    | .product [k,val] =>
      if unit_ : op.isSet → val = .word then return ⟨pair,k,val,params,eq,unit_,← op.read p q⟩
      none
    | _ => none

def reader (op : Method) : Resident.Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => header? rs p q op⟩

end Projection

end Into

end ViveProofs.Libraries.BTree
