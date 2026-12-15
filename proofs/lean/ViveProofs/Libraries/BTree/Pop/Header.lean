-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pop.Worker

namespace ViveProofs.Libraries.BTree.Pop

open Vive.Core Reference Library IndexedSort

def name (set last : Bool) :=
  (if set then "btree_set_pop_" else "btree_pop_") ++ (if last then "last" else "first")

def Impl (p : Checked) (q : CheckedProc) (set last : Bool) :=
  if set then Set.Layout p q last else Map.Layout p q last

def read (p : Checked) (q : CheckedProc) : (set last : Bool) → Option (Impl p q set last)
  | false,last => Map.inspect p q last
  | true,last => Set.inspect p q last

theorem pop (set last : Bool) (g : Impl p q set last) (x : Pages.Indexed v) :
    Produces p pol (Machine.frame q (fields set v none)) m (post set last v m) := by
  cases set
  · exact Map.worker g x
  exact Set.worker g x

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (set last : Bool) where
  schema : Schema rs
  data : Ty
  receiver : schema.Receiver set data
  params : q.decl.args.map (·.ty) = [data,if set then schema.keyTy else schema.pairTy]
  worker : Impl p q set last

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (set last : Bool) :
    Option (Header rs p q set last) := do
  let tys := q.decl.args.map (·.ty)
  let [t,_] := tys | none
  let s ← Schema.receiver? rs p set t
  if eq : tys=[t,if set then s.val.keyTy else s.val.pairTy] then
    return ⟨s.val,t,s.property,eq,← read p q set last⟩
  none

def reader (set last : Bool) : Resident.Reader :=
  ⟨name set last,fun rs p q => Header rs p q set last,fun rs p q => header? rs p q set last⟩

end ViveProofs.Libraries.BTree.Pop
