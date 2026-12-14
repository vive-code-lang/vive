-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Planning.Memory
import ViveProofs.Libraries.Resident.KeySort.Merge.Worker
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Worker

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Planning

open Stable (Indices Run Runs)
open Stable.Scratch

structure Layout (p : Checked) (q : CheckedProc) (plan : StructuralKeys.Plan) where
  merge : Target p
  body : Body q (Stable.IndexPlan.code false merge.name) 13
  work : Merge.Layout p merge.proc plan

def inspect (p : Checked) (q : CheckedProc) (plan : StructuralKeys.Plan) : Option (Layout p q plan) := do
  let t ← target p q 18
  return ⟨t,(← body? q (Stable.IndexPlan.code false t.name) 13).down,← Merge.inspect p t.proc plan⟩

def args (v : Rows) (out : Option Indices) := #[v.slot,out.bind Indices.slot]

def base (v : Rows) (out tmp : Option Indices) (s : Bank) :=
  let slots := ((s.set 0 v.slot).set 1 (out.bind Indices.slot)).set 2 (tmp.bind Indices.slot)
  (slots.set 3 (reg v.n)).set 4 none

structure Answer (v : Rows) (pol : RunPolicy) (m : Memory) (out : Option Indices) (after : Memory) : Prop where
  reserved : Reservation pol m v.n out after
  sorted : ∀ idx, out = some idx → Run v.positions idx.map 0 v.n

theorem Answer.yes {v : Rows} (ready : Reservation pol m v.n (some a) after)
    (sorted : Run v.positions a.map 0 v.n) : Answer v pol m (some a) after :=
  ⟨ready,fun _ e => Option.some.inj e ▸ sorted⟩

theorem Answer.no {v : Rows} (ready : Reservation pol m v.n none after) : Answer v pol m none after :=
  ⟨ready,fun _ bad => by cases bad⟩

def result (v : Rows) (pol : RunPolicy) (m : Memory) : Post := fun ok slots final_ =>
  ∃ idx, ok = idx.isSome ∧ slots = args v idx ∧ Answer v pol m idx final_

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 15
theorem done {idx : Option Indices} (site : q.code[pc]? = some (.ret idx.isSome)) (pref : Prefix (args v idx) (packed 15 s))
    (post : Answer v pol m idx after) : PC p pol q pc after s (result v pol m) :=
  At.finish site _ pref ⟨idx,rfl,rfl,post⟩

end Planning

end ViveProofs.Libraries.Resident.KeySort
