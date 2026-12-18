-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Query

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

structure Header (rs : List Record) (p : Checked) (q : CheckedProc) (op : Test) where
  schema : Schema rs
  setTy : Ty
  receiver : schema.Receiver true setTy
  params : q.decl.args.map (·.ty) = [.ref setTy,.ref setTy,.boolean]
  worker : op.Impl p q schema.projection

def header? (rs : List Record) (p : Checked) (q : CheckedProc) (op : Test) : Option (Header rs p q op) := do
  let ts : List Ty := q.decl.args.map (·.ty)
  let some (.ref setTy) := ts.head? | none
  let s ← Schema.receiver? rs p true setTy
  if eq : ts = [.ref setTy,.ref setTy,.boolean] then
    return ⟨s.val,setTy,s.property,eq,← op.inspect p q s.val.projection⟩
  else none

def reader (op : Test) : Resident.Reader :=
  ⟨op.name,fun rs p q => Header rs p q op,fun rs p q => header? rs p q op⟩

theorem Test.listed (op : Test) : op ∈ methods := by cases op <;> simp [methods]

end Relations

end ViveProofs.Libraries.BTree
