-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Planning.Memory
import ViveProofs.Libraries.Resident.KeySort.Merge.Worker
import ViveProofs.Libraries.Resident.Stable.IndexPlan.Passes

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Planning

open Stable (Indices Run Runs)
open Stable.Scratch

def code (merge : String) : List Instr :=
  [.step (.len 4 0) 1 1,
   .step (.alloc 1 (.reg 4)) 2 32,
   .step (.set 5 (.lit 0)) 3 3,
   .step (.cmp .lt (.reg 5) (.reg 4)) 4 7,
   .step (.store 1 (.reg 5) (.reg 5)) 5 31,
   .step (.bin .add 5 (.reg 5) (.lit 1)) 6 6,
   .jump 3,
   .step (.cmp .lt (.lit 1) (.reg 4)) 8 29,
   .step (.alloc 2 (.reg 4)) 9 31,
   .step (.set 6 (.lit 1)) 10 10,
   .step (.set 7 (.lit 0)) 11 11,
   .step (.cmp .lt (.reg 7) (.reg 4)) 12 21,
   .step (.bin .sub 8 (.reg 4) (.reg 7)) 13 13,
   .step (.select .lt 9 (.reg 6) (.reg 8) (.reg 6) (.reg 8)) 14 14,
   .step (.bin .add 9 (.reg 7) (.reg 9)) 15 15,
   .step (.bin .sub 8 (.reg 4) (.reg 9)) 16 16,
   .step (.select .lt 10 (.reg 6) (.reg 8) (.reg 6) (.reg 8)) 17 17,
   .step (.bin .add 10 (.reg 9) (.reg 10)) 18 18,
   .step (.call merge [] [0, 1, 2, 7, 9, 10] []) 19 30,
   .step (.set 7 (.reg 10)) 20 20,
   .jump 11,
   .step (.move 1 3) 22 22,
   .step (.move 2 1) 23 23,
   .step (.move 3 2) 24 24,
   .step (.bin .sub 11 (.reg 4) (.reg 6)) 25 25,
   .step (.cmp .lt (.reg 6) (.reg 11)) 26 28,
   .step (.bin .add 6 (.reg 6) (.reg 6)) 27 27,
   .jump 10,
   .step (.drop 2) 29 29,
   .ret true,
   .step (.drop 2) 31 31,
   .step (.drop 1) 32 32,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (plan : StructuralKeys.Plan) where
  merge : Target p
  body : Body q (code merge.name) 10
  work : Merge.Layout p merge.proc plan

def inspect (p : Checked) (q : CheckedProc) (plan : StructuralKeys.Plan) : Option (Layout p q plan) := do
  let t ← target p q 18
  return ⟨t,(← body? q (code t.name) 10).down,← Merge.inspect p t.proc plan⟩

def args (v : Rows) (out : Option Indices) := #[v.slot,out.bind Indices.slot]

def base (v : Rows) (out tmp : Option Indices) (s : Bank) :=
  let slots := ((s.set 0 v.slot).set 1 (out.bind Indices.slot)).set 2 (tmp.bind Indices.slot)
  (slots.set 3 none).set 4 (reg v.n)

def seed (v : Rows) (src : Indices) (i : Nat) (s : Bank) := (base v src none s).set 5 (reg i)
def pass (v : Rows) (src dst : Indices) (width : Nat) (s : Bank) := (base v src dst s).set 6 (reg width)
def state (v : Rows) (src dst : Indices) (width k : Nat) (s : Bank) := (pass v src dst width s).set 7 (reg k)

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

abbrev PC (p : Checked) (pol : RunPolicy) (q : CheckedProc) := At p pol q 12
abbrev Active (p : Checked) (pol : RunPolicy) (q : CheckedProc) (v : Rows) (m : Memory) (pc : Nat) (s : Bank) :=
  PC p pol q pc (acquired m v.n) s (result v pol m)

structure Grants (pol : RunPolicy) (m : Memory) (n : Nat) : Prop where
  many : 1 < n
  first : permits pol m n
  next : permits pol (grant m n) n

abbrev Written (v : Rows) := Indices.Written v.positions v.n

def NextPass (p : Checked) (pol : RunPolicy) (q : CheckedProc) (v : Rows) (m : Memory) (width : Nat) :=
  ∀ src dst, pair m v.n src dst → Runs v.positions src.map v.n width 0 → ∀ s,
    Active p pol q v m 10 (pass v src dst width s)

def Sweep (p : Checked) (pol : RunPolicy) (q : CheckedProc) (v : Rows) (m : Memory) (width k : Nat) :=
  ∀ src dst, pair m v.n src dst → Runs v.positions src.map v.n width k → Written v (width+width) k dst → ∀ s,
    Active p pol q v m 11 (state v src dst width k s)

theorem done {idx : Option Indices} (site : q.code[pc]? = some (.ret idx.isSome)) (pref : Prefix (args v idx) (packed 12 s))
    (post : Answer v pol m idx after) : PC p pol q pc after s (result v pol m) :=
  At.finish site _ pref ⟨idx,rfl,rfl,post⟩

end Planning

end ViveProofs.Libraries.Resident.KeySort
