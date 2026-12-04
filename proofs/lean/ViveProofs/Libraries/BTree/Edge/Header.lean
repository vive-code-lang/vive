-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Edge.Set
import ViveProofs.Libraries.BTree.Header

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Edge

open Resident (dropRef)

def name (set last : Bool) :=
  let which := if last then "last" else "first"
  if set then "btree_set_" ++ which else "btree_" ++ which ++ "_key_value"

def Impl (p : Checked) (q : CheckedProc) (last : Bool) : Bool → Type
  | true => Set.Layout p q last
  | false => Map.Layout p q last

def read (p : Checked) (q : CheckedProc) (last : Bool) : (set : Bool) → Option (Impl p q last set)
  | true => Set.inspect p q last
  | false => Map.inspect p q last

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (set last : Bool) where
  outer : Ty
  schema : Schema rs
  receiver : schema.Receiver set outer
  params : q.decl.args.map (·.ty) = [Ty.ref outer,.ref (if set then schema.keyTy else schema.pairTy)]
  worker : Impl p q last set

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (set last : Bool) : Option (Header rs p q set last) := do
  let types : List Ty := q.decl.args.map (·.ty)
  let some (.ref receiver) := types.head? | none
  let s ← Schema.receiver? rs p set receiver
  if eq : types = [Ty.ref receiver,.ref (if set then s.val.keyTy else s.val.pairTy)] then
    return ⟨receiver,s.val,s.property,eq,← read p q last set⟩
  none

def reader (set last : Bool) : Resident.Reader :=
  ⟨name set last,fun rs p q => Header rs p q set last,fun rs p q => header? rs p q set last⟩

def params (set : Bool) := if set then Set.args else Map.args
def output (set : Bool) := if set then key else item

/-- First and last descend a single spine and borrow the original
    resident at the endpoint, including a binding stored at slot zero. -/
theorem Header.correct {set : Bool} (h : Header rs p q set last) (v : Arena) (valid : Valid v) :
    ∃ fuel, Returns p pol fuel (Machine.frame q (Edge.params set v none)) m (rank v last).isSome
      (Edge.params set v (output set v last)) m := by
  cases set with
  | false => exact Map.worker h.worker v valid
  | true => exact Set.worker h.worker v valid

end Edge

end ViveProofs.Libraries.BTree
