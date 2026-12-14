-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.WordPlanner.Model
import ViveProofs.Libraries.Resident.Cached.WordPlanner.Runs.Worker
import ViveProofs.Libraries.Resident.Cached.Planner

namespace ViveProofs.Libraries.Resident.Cached.WordPlanner

open Vive.Core Reference Library IndexedSort

open Stable (Indices)
open KeySort (Rows)
open KeySort.Direction (Class Matches)

def code (dir run_ merge sort : String) : List Instr :=
  [.step (.set 9 (.lit 0)) 1 1,
   .step (.call dir [] [0, 2] []) 2 14,
   .step (.cmp .eq (.reg 2) (.lit 2)) 5 3,
   .step (.alloc 3 (.lit 0)) 4 14,
   .jump 12,
   .step (.len 4 0) 6 6,
   .step (.call run_ [] [0, 9, 4, 5, 6] []) 7 14,
   .step (.call run_ [] [0, 5, 4, 7, 8] []) 8 14,
   .step (.cmp .eq (.reg 7) (.reg 4)) 9 11,
   .step (.call merge [] [0, 5, 4, 6, 8, 3] []) 10 14,
   .jump 12,
   .step (.call sort [] [0, 3] []) 12 14,
   .step (.pack 1 [2, 3]) 13 13,
   .ret true,
   .ret false]

structure Pairing (p : Checked) where
  first : Target p
  merge : Target p
  radix : Target p
  left : Runs.Layout p first.proc
  whole : Merge.Layout p merge.proc
  many : Radix.Worker.Layout p radix.proc

def pairing (p : Checked) (q : CheckedProc) : Option (Pairing p) := do
  let a ← target p q 6
  let b ← target p q 9
  let c ← target p q 11
  return ⟨a,b,c,← Runs.inspect p a.proc,← Merge.inspect p b.proc,← Radix.Worker.inspect p c.proc⟩

structure Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) where
  dir : Target p
  calls : Pairing p
  body : Body q (code dir.name calls.first.name calls.merge.name calls.radix.name) 8
  direction : KeySort.Direction.Layout p dir.proc projection
  word : projection = .atom .word

def inspect (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) : Option (Layout p q projection) := do
  if ok : projection = .atom .word then
    let a ← target p q 1
    let b ← pairing p q
    let body ← body? q (code a.name b.first.name b.merge.name b.radix.name) 8
    return ⟨a,b,body.down,← KeySort.Direction.inspect p a.proc projection,ok⟩
  else none

def answer (v : Rows) (pol : RunPolicy) (m : Memory) : Post := fun ok slots after =>
  ∃ out, ok = out.isSome ∧ slots = Planner.args v out ∧ Produced v pol m out after

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (v : Rows) (m : Memory) (pc : Nat) (after : Memory) (s : Bank) :=
  At p pol q 10 pc after s (answer v pol m)

def state (v : Rows) (c : Class) (a : Option Indices) (s : Bank) :=
  (((s.set 0 v.slot).set 1 none).put 2 c.word).set 3 (a.bind Indices.slot)

def split {v : Rows} (r : Split v) (s : Bank) :=
  let t := ((state v .mixed none s).set 5 (reg r.mid)).set 7 (reg r.cut)
  ((t.set 6 (reg (Runs.flag r.left))).set 8 (reg (Runs.flag r.right))).set 4 (reg v.n)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {v : Rows} {m after : Memory} (g : Layout p q v.plan)

include g

theorem packed_ (plan : Plan) (post : Produced v pol m (some plan) after) (s : Bank) :
    PC p pol q v m 12 after (state v plan.tag plan.indices s) := by
  let end_ := (((state v plan.tag none s).set 2 none).set 1 (some plan.value))
  refine At.advance (g.body.site 12) (ok:=true) (t:=end_) (after:=after) rfl ?_
  exact At.finish (g.body.site 13) (Planner.args v plan) rfl ⟨some plan,rfl,rfl,post⟩

theorem endMixed (ready : ∀ s, PC p pol q v m 12 after s → PC p pol q v m pc after s) (a : Option Indices)
    (post : Produced v pol m (a.map Plan.mixed) after) (s : Bank) :
    PC p pol q v m (if a.isSome then pc else 14) after (state v .mixed a s) := by
  cases a with
  | none => exact At.finish (g.body.site 14) (Planner.args v none) rfl ⟨none,rfl,rfl,post⟩
  | some t => exact ready _ (packed_ g (Plan.mixed t) post s)

end ViveProofs.Libraries.Resident.Cached.WordPlanner
