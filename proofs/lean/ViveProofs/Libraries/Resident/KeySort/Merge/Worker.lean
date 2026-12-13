-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Compare
import ViveProofs.Libraries.Resident.Stable.Merge.Loop

namespace ViveProofs.Libraries.Resident.KeySort.Merge

open Vive.Core Reference Library IndexedSort
open Stable

structure Layout (p : Checked) (q : CheckedProc) (plan : StructuralKeys.Plan) where
  cmp : Target p
  body : Body q (IndexMerge.code false cmp.name) 6
  compare : Compare.Layout p cmp.proc plan

def inspect (p : Checked) (q : CheckedProc) (plan : StructuralKeys.Plan) : Option (Layout p q plan) := do
  let c ← target p q 8
  return ⟨c,(← body? q (IndexMerge.code false c.name) 6).down,← Compare.inspect p c.proc plan⟩

def reader (v : Rows) : IndexMerge.Reader false :=
  ⟨v.slot,none,v.order,v.values,v.n,v.sized,False⟩

theorem reads {v : Rows} (g : Layout p q v.plan) : IndexMerge.Compares (reader v) p g.cmp.proc pol m := by
  intro i j a b r
  obtain ⟨fuel,rank,run,post⟩ := Compare.worker (pol := pol) (m := m) (v := v) g.compare a b (word r)
  exact ⟨fuel,some rank,run,post⟩

end ViveProofs.Libraries.Resident.KeySort.Merge
