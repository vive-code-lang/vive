-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Append.Model
import ViveProofs.Libraries.BinaryHeap.Range.Build
import ViveProofs.Libraries.BinaryHeap.Rise.Worker

namespace ViveProofs.Libraries.BinaryHeap.Append.Extend

open Vive.Core Reference Library IndexedSort
open StructuralKeys (Plan)
open Resident (Storage)

def code (rise build : String) : List Instr :=
  [.step (.set 8 (.lit 0)) 1 1,
   .step (.reserve 0 (.reg 4)) 2 15,
   .step (.take 1 5) 3 5,
   .step (.put 0 5) 4 3,
   .jump 2,
   .step (.bin .shr 6 (.reg 2) (.lit 3)) 6 6,
   .step (.cmp .le (.reg 3) (.reg 6)) 7 13,
   .step (.cmp .lt (.reg 2) (.reg 4)) 8 12,
   .step (.set 7 (.reg 2)) 9 9,
   .step (.call rise [] [0, 7] []) 10 9,
   .step (.bin .add 2 (.reg 2) (.lit 1)) 11 11,
   .jump 7,
   .jump 14,
   .step (.call build [] [0, 8, 4] []) 14 13,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) (k : Plan) where
  climb : Target p
  heap : Target p
  rise : Rise.Layout p climb.proc k
  build : Range.Build p heap.proc k
  body : Body q (code climb.name heap.name) 4

def inspect (p : Checked) (q : CheckedProc) (k : Plan) : Option (Layout p q k) := do
  let a ← target p q 9
  let b ← target p q 13
  return ⟨a,b,←Rise.inspect p a.proc k,←Range.build? p b.proc k,(←body? q (code a.name b.name) 4).down⟩

def slots (a b : HeapAt k) (cap : Nat) (xs ys : Storage) (i : Nat) :=
  #[some (.buffer cap xs),some (.buffer b.cap ys),reg i,reg b.xs.size,reg (total a b)]
def args (a b : HeapAt k) := slots a b a.cap a.xs b.xs a.xs.size
def completed (a b : HeapAt k) (xs : Storage) (i : Nat) := slots a b (room a b) xs #[] i

def result (a b : HeapAt k) (pol : RunPolicy) (m : Memory) : Post := fun ok fields mem =>
  ok=(request a b pol m).1 ∧ mem=(request a b pol m).2 ∧
  if ok then ∃ xs i, fields=completed a b xs i ∧ Repaired k (total a b) (collect a.xs b.xs) xs
  else fields=args a b

def live (a b : HeapAt k) (cap : Nat) (xs ys : Storage) (i : Nat) (s : Bank) :=
  let s := (s.set 0 (some (.buffer cap xs))).set 1 (some (.buffer b.cap ys))
  ((s.set 2 (reg i)).set 3 (reg b.xs.size)).set 4 (reg (total a b))

def working (a b : HeapAt k) (xs ys : Storage) (i : Nat) (s : Bank) :=
  ((live a b (room a b) xs ys i s).set 5 none).set 8 (reg 0)

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (P : Post)
    (pc : Nat) (f : Bank → Bank) := ∀ s, At p pol q 9 pc m (f s) P

end ViveProofs.Libraries.BinaryHeap.Append.Extend
