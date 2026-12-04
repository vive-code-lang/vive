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
  [.step (.set 13 (.lit 0)) 1 1,
   .step (.call dir [] [0, 4] []) 2 22,
   .step (.cmp .eq (.reg 4) (.lit 2)) 3 19,
   .step (.len 8 0) 4 4,
   .step (.call run_ [] [0, 13, 8, 9, 10] []) 5 22,
   .step (.set 2 (.reg 9)) 6 6,
   .step (.clear 9) 7 7,
   .step (.set 5 (.reg 10)) 8 8,
   .step (.clear 10) 9 9,
   .step (.call run_ [] [0, 2, 8, 11, 12] []) 10 22,
   .step (.set 3 (.reg 11)) 11 11,
   .step (.clear 11) 12 12,
   .step (.set 6 (.reg 12)) 13 13,
   .step (.clear 12) 14 14,
   .step (.cmp .eq (.reg 3) (.reg 8)) 15 17,
   .step (.call merge [] [0, 2, 8, 5, 6, 7] []) 16 22,
   .jump 20,
   .step (.call sort [] [0, 7] []) 18 22,
   .jump 20,
   .step (.alloc 7 (.lit 0)) 20 22,
   .step (.pack 1 [4, 7]) 21 21,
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
  let a ← target p q 4
  let b ← target p q 15
  let c ← target p q 17
  return ⟨a,b,c,← Runs.inspect p a.proc,← Merge.inspect p b.proc,← Radix.Worker.inspect p c.proc⟩

structure Layout (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) where
  dir : Target p
  calls : Pairing p
  body : Body q (code dir.name calls.first.name calls.merge.name calls.radix.name) 12
  direction : KeySort.Direction.Layout p dir.proc projection
  word : projection = .atom .word

def inspect (p : Checked) (q : CheckedProc) (projection : StructuralKeys.Plan) : Option (Layout p q projection) := do
  if ok : projection = .atom .word then
    let a ← target p q 1
    let b ← pairing p q
    let body ← body? q (code a.name b.first.name b.merge.name b.radix.name) 12
    return ⟨a,b,body.down,← KeySort.Direction.inspect p a.proc projection,ok⟩
  else none

def answer (v : Rows) (pol : RunPolicy) (m : Memory) : Post := fun ok slots after =>
  ∃ out, ok = out.isSome ∧ slots = Planner.args v out ∧ Produced v pol m out after

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) (v : Rows) (m : Memory) (pc : Nat) (after : Memory) (s : Bank) :=
  At p pol q 14 pc after s (answer v pol m)

def state (v : Rows) (c : Class) (a : Option Indices) (s : Bank) :=
  (((s.set 0 v.slot).set 1 none).put 4 c.word).set 7 (a.bind Indices.slot)

def split {v : Rows} (r : Split v) (s : Bank) :=
  let t := ((state v .mixed none s).set 2 (reg r.mid)).set 3 (reg r.cut)
  ((t.set 5 (reg (Runs.flag r.left))).set 6 (reg (Runs.flag r.right))).set 8 (reg v.n)

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {v : Rows} {m after : Memory} (g : Layout p q v.plan)

include g

theorem packed_ (plan : Plan) (post : Produced v pol m (some plan) after) (s : Bank) :
    PC p pol q v m 20 after (state v plan.tag plan.indices s) := by
  let end_ := (((state v plan.tag none s).set 4 none).set 1 (some plan.value))
  refine At.advance (g.body.site 20) (ok:=true) (t:=end_) (after:=after) rfl ?_
  exact At.finish (g.body.site 21) (Planner.args v plan) rfl ⟨some plan,rfl,rfl,post⟩

theorem endMixed (jump_ : q.code[pc]? = some (.jump 20)) (a : Option Indices)
    (post : Produced v pol m (a.map Plan.mixed) after) (s : Bank) :
    PC p pol q v m (if a.isSome then pc else 22) after (state v .mixed a s) := by
  cases a with
  | none => exact At.finish (g.body.site 22) (Planner.args v none) rfl ⟨none,rfl,rfl,post⟩
  | some t => exact At.jump jump_ (packed_ g (Plan.mixed t) post s)

end ViveProofs.Libraries.Resident.Cached.WordPlanner
