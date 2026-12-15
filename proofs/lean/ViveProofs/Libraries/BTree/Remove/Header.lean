-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Remove.Projection

namespace ViveProofs.Libraries.BTree.Remove

open Vive.Core Reference Library IndexedSort
open StructuralKeys (Plan)

def Impl (p : Checked) (q : CheckedProc) (k : Plan) : Kind → Type
  | .pair => Pair.Layout p q k
  | .value => Map.Layout p q k
  | .key => Set.Layout p q k

def read (p : Checked) (q : CheckedProc) (k : Plan) : (op : Kind) → Option (Impl p q k op)
  | .pair => Pair.inspect p q k
  | .value => Map.inspect p q k
  | .key => Set.inspect p q k

/-- The exact resident is selected by the query's ordering
    projection. Only value-only removal releases its stored key. -/
theorem remove {v : Arena} (op : Kind) (g : Impl p q v.projection op)
    (x : Pages.Indexed v) (ready : v.projection.Ready key) :
    Produces p pol (Machine.frame q (fields op v key none)) m (answer op v key m) := by
  obtain ⟨n,rfl⟩ := Entry.Needle.chosen v key ready
  have step : Produces p pol (Machine.frame q (fields op v n.needle none)) m (post op n m) := by
    cases op
    · exact Pair.worker g n x
    · exact Map.worker g n x
    exact Set.worker g n x
  exact step.weaken fun _ _ _ done => ⟨n,rfl,done⟩

def Kind.output (s : Schema rs) : Kind → Ty
  | .pair => s.pairTy
  | .value => s.valueTy
  | .key => s.keyTy

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Kind) where
  schema : Schema rs
  data : Ty
  receiver : schema.Receiver op.set data
  params : q.decl.args.map (·.ty) = [data,.ref schema.keyTy,op.output schema]
  worker : Impl p q schema.projection op

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (op : Kind) : Option (Header rs p q op) := do
  let tys := q.decl.args.map (·.ty)
  let [t,_,_] := tys | none
  let s ← Schema.receiver? rs p op.set t
  if eq : tys=[t,.ref s.val.keyTy,op.output s.val] then
    return ⟨s.val,t,s.property,eq,← read p q s.val.projection op⟩
  none

def reader (op : Kind) : Resident.Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => header? rs p q op⟩

end ViveProofs.Libraries.BTree.Remove
