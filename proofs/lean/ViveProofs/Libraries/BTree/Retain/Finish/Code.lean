-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Finish.Model
import ViveProofs.Libraries.BTree.Traversal.Advance.Current
import ViveProofs.Libraries.BTree.Projection.Owned

namespace ViveProofs.Libraries.BTree.Retain.Finish

open Vive.Core Reference Library IndexedSort Traversal

def code (step build : String) : List Instr :=
  [.step (.unpack 0 [2,3,4]) 1 1,.step (.unpack 2 [1,5,6,7]) 2 2,
   .step (.unpack 1 [12,13,14,15,16,17,18,19]) 3 3,
   .step (.cmp .eq (.reg 4) (.lit 0)) 15 4,
   .step (.borrow 8 12 ⟨false,[]⟩) 5 5,
   .step (.clear 9) 6 6,
   .step (.call step [] [8,5,6,7,9] []) 7 22,
   .step (.store 14 (.reg 9) (.reg 3)) 9 8,.jump 7,
   .step (.bin .add 3 (.reg 9) (.lit 1)) 10 10,.jump 5,
   .step (.slen 10 13) 12 12,.step (.scalar 11 (.boolSet false)) 13 13,
   .step (.call build [] [12,14,3,10,11,15,16] []) 14 18,
   .step (.set 17 (.lit 0)) 15 15,.step (.drop 5) 16 16,
   .step (.pack 1 [12,13,14,15,16,17,18,19]) 17 17,.ret true,
   .step (.pack 1 [12,13,14,15,16,17,18,19]) 19 19,
   .step (.pack 2 [1,5,6,7]) 20 20,.step (.pack 0 [2,3,4]) 21 21,.ret false,
   .step (.endLoans [8]) 11 11]

structure Layout (p : Checked) (q : CheckedProc) where
  step : Target p
  build : Target p
  body : Body q (code step.name build.name) 18
  advance : Advance.Layout p step.proc
  repack : Repack.Layout build.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let step ← target p q 6
  let build ← target p q 13
  let body ← body? q (code step.name build.name) 18
  return ⟨step,build,body.down,← Advance.inspect p step.proc,← Repack.inspect build.proc⟩

def opened (u : State) (v : Arena) (t : Tape) (s : Bank) : Bank
  | 0 | 1 => none
  | 3 => word u.head
  | 5 => t.path.slot
  | 6 => reg t.used
  | 7 => word 0
  | i => if 12 ≤ i ∧ i < 20 then (u.fields v)[i-12]? else s i

def reading (u : State) (v : Arena) (t : Tape) (s : Bank) := (opened u v t s).set 8 (ref v.table)

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (P : Post) (pc : Nat) (b : Bank → Bank) :=
  ∀ s, At p pol q 20 pc m (b s) P

end ViveProofs.Libraries.BTree.Retain.Finish
