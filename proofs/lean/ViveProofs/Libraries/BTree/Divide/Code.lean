-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Count.Worker
import ViveProofs.Libraries.BTree.Divide.Collect.Worker
import ViveProofs.Libraries.BTree.Divide.Bulk.Worker
import ViveProofs.Libraries.BTree.Divide.Outcome
import ViveProofs.Libraries.BTree.Insert.Initial

namespace ViveProofs.Libraries.BTree.Divide

open Vive.Core Reference Library IndexedSort

structure Targets (p : Checked) where
  count : Target p
  alloc : Target p
  init : Target p
  bulk : Target p
  collect : Target p
  release : Target p

def code (t : Targets p) : List Instr :=
  [.step (.set 14 (.lit 0)) 1 1,
   .step (.borrow 3 0 ⟨false,[]⟩) 2 2,
   .step (.call t.count.name [] [3, 1, 4, 5] []) 28 29,
   .step (.cmp .eq (.reg 4) (.lit 0)) 4 7,
   .step (.call t.alloc.name [] [14, 6] []) 5 27,
   .step (.move 6 2) 6 6,
   .jump 19,
   .step (.call t.init.name [] [7, 4] []) 8 27,
   .step (.move 7 2) 9 9,
   .step (.borrow 9 0 ⟨false,[1]⟩) 10 10,
   .step (.slen 8 9) 11 11,
   .step (.drop 9) 12 12,
   .step (.cmp .le (.lit 64) (.reg 4)) 13 18,
   .step (.bin .shr 10 (.reg 8) (.lit 3)) 14 14,
   .step (.bin .mul 11 (.reg 10) (.lit 3)) 15 15,
   .step (.cmp .le (.reg 11) (.reg 4)) 16 18,
   .step (.call t.bulk.name [] [0, 2, 4, 5, 8] []) 17 25,
   .jump 19,
   .step (.call t.collect.name [] [0, 2, 4, 5] []) 19 25,
   .step (.cmp .eq (.reg 5) (.lit 0)) 20 24,
   .step (.move 2 12) 21 21,
   .step (.move 0 13) 22 22,
   .step (.move 12 0) 23 23,
   .step (.move 13 2) 24 24,
   .ret true,
   .step (.call t.release.name [] [2] []) 27 26,
   .jump 25,
   .ret false,
   .step (.endLoans [3]) 3 3,
   .step (.endLoans [3]) 27 27]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) extends Targets p where
  size : Count.Layout p count.proc key
  empty : Vacancy.Allocation.Layout p alloc.proc
  fresh : Vacancy.Init.Layout p init.proc
  rebuild : Bulk.Layout p bulk.proc
  gather : Collect.Layout p collect.proc
  body : Body q (code toTargets) 12

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let t : Targets p := ⟨← target p q 2,← target p q 4,← target p q 7,← target p q 16,← target p q 18,← target p q 25⟩
  return ⟨t,←Count.inspect p t.count.proc key,←Vacancy.Allocation.inspect p t.alloc.proc,←Vacancy.Init.inspect p t.init.proc,
    ←Bulk.inspect p t.bulk.proc,←Collect.inspect p t.collect.proc,(←body? q (code t) 12).down⟩

variable {v : Arena}

def value (set : Bool) (u : Arena) := if set then u.set else u.object

def args (set : Bool) (x : Entry.Needle v) (a : Arena) (b : Option Arena) :=
  #[some (value set a),ref x.needle,b.map (value set)]

def post (set : Bool) (x : Entry.Needle v) (pol : RunPolicy) (m : Memory) : Post :=
  fun ok vals after => ∃ a b, vals=args set x a b ∧ Outcome x pol m ok a b after

def counted (x : Entry.Needle v) (s : Bank) :=
  let s := ((s.set 0 (some v.object)).set 1 (ref x.needle)).set 2 none
  let s := ((s.set 4 (reg (moving x).n)).set 5 (reg (high x).toNat)).set 14 (reg 0)
  (s.set 6 none).set 7 none

def carry (x : Entry.Needle v) (a b : Arena) (s : Bank) :=
  (((s.set 0 (some a.object)).set 1 (ref x.needle)).set 2 (some b.object)).set 5 (reg (high x).toNat)

def ready (x : Entry.Needle v) (small : Arena) (s : Bank) :=
  ((carry x v small s).set 4 (reg (moving x).n)).set 8 (reg v.n)

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (P : Post)
    (pc : Nat) (patch : Bank → Bank) := ∀ s, At p pol q 15 pc m (patch s) P

end ViveProofs.Libraries.BTree.Divide
