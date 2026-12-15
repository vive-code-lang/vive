-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Append.Reserve
import ViveProofs.Libraries.IndexedSort.Records

namespace ViveProofs.Libraries.BinaryHeap.Append

open Vive.Core Reference Library IndexedSort
open StructuralKeys (Plan)

def code (extend swap_ : String) : List Instr :=
  [.step (.unpack 0 [4]) 1 1,
   .step (.unpack 1 [5]) 2 2,
   .step (.len 6 4) 3 3,
   .step (.len 7 5) 4 4,
   .step (.set 3 (.reg 6)) 5 5,
   .step (.set 2 (.reg 7)) 6 6,
   .step (.cmp .eq (.reg 7) (.lit 0)) 7 10,
   .step (.pack 1 [5]) 8 8,
   .step (.pack 0 [4]) 9 9,
   .ret true,
   .step (.cmp .eq (.reg 6) (.lit 0)) 27 11,
   .step (.bin .add 8 (.reg 6) (.reg 7)) 12 12,
   .step (.cmp .le (.reg 6) (.reg 8)) 13 31,
   .step (.capacity 10 4) 14 14,
   .step (.select .le 11 (.reg 8) (.reg 10) (.lit 1) (.lit 0)) 15 15,
   .step (.set 9 (.reg 11)) 16 16,
   .step (.capacity 13 5) 17 17,
   .step (.select .le 14 (.reg 8) (.reg 13) (.lit 1) (.lit 0)) 18 18,
   .step (.set 12 (.reg 14)) 19 19,
   .step (.cmp .lt (.reg 14) (.reg 11)) 22 20,
   .step (.cmp .eq (.reg 11) (.reg 14)) 21 26,
   .step (.cmp .le (.reg 7) (.reg 6)) 22 26,
   .step (.call extend [] [4, 5, 3, 2, 8] []) 23 31,
   .step (.pack 1 [5]) 24 24,
   .step (.pack 0 [4]) 25 25,
   .ret true,
   .step (.call extend [] [5, 4, 2, 3, 8] []) 27 31,
   .step (.call swap_ [] [4, 5] []) 28 31,
   .step (.pack 1 [5]) 29 29,
   .step (.pack 0 [4]) 30 30,
   .ret true,
   .step (.pack 1 [5]) 32 32,
   .step (.pack 0 [4]) 33 33,
   .ret false]

def swapCode : List Instr :=
  [.step (.move 0 2) 1 1,.step (.move 1 0) 2 2,.step (.move 2 1) 3 3,.ret true]

structure Layout (p : Checked) (q : CheckedProc) (k : Plan) where
  merge : Target p
  switch : Target p
  extend : Extend.Layout p merge.proc k
  swap_ : Body switch.proc swapCode 1
  body : Body q (code merge.name switch.name) 13

def inspect (p : Checked) (q : CheckedProc) (k : Plan) : Option (Layout p q k) := do
  let a ← target p q 22
  let b ← target p q 27
  return ⟨a,b,←Extend.inspect p a.proc k,(←body? b.proc swapCode 1).down,(←body? q (code a.name b.name) 13).down⟩

def HeapAt.buf (s : HeapAt k) := Value.buffer s.cap s.xs
def stores (x y : Value) (s : Bank) := (((s.set 0 none).set 1 none).set 4 (some x)).set 5 (some y)
def inputs (a b : HeapAt k) (s : Bank) :=
  let s := stores a.buf b.buf s
  let s := (s.set 3 (reg a.xs.size)).set 2 (reg b.xs.size)
  ((s.set 6 (reg a.xs.size)).set 7 (reg b.xs.size)).set 8 (reg (total a b))

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (P : Post)
    (pc : Nat) (f : Bank → Bank) := ∀ s, At p pol q 15 pc m (f s) P

def owners (x y : Value) := #[some (Value.record [x]),some (Value.record [y])]

end ViveProofs.Libraries.BinaryHeap.Append
