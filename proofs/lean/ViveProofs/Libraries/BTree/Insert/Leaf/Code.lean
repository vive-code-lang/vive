-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Leaf.Path
import ViveProofs.Libraries.BTree.Entry.Replace.Slot

namespace ViveProofs.Libraries.BTree.Insert.Leaf

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def code (name : String) : List Instr :=
  [.step (.unpack 0 [5, 6, 7, 8, 9, 10, 11, 12]) 1 1,
   .step (.cmp .eq (.reg 12) (.lit 0)) 2 5,
   .step (.set 14 (.reg 11)) 3 3,
   .step (.bin .add 11 (.reg 11) (.lit 1)) 4 4,
   .jump 7,
   .step (.bin .sub 14 (.reg 12) (.lit 1)) 6 6,
   .step (.load 12 7 (.reg 14)) 7 24,
   .step (.load 15 5 (.reg 1)) 8 24,
   .step (.bin .add 17 (.reg 1) (.lit 1)) 9 9,
   .step (.bin .add 16 (.reg 17) (.reg 2)) 10 10,
   .step (.cmp .eq (.reg 2) (.reg 15)) 14 11,
   .step (.bin .add 18 (.reg 16) (.lit 1)) 12 12,
   .step (.bin .sub 19 (.reg 15) (.reg 2)) 13 13,
   .step (.call name [] [5, 16, 18, 19] []) 14 24,
   .step (.store 5 (.reg 16) (.reg 14)) 15 24,
   .step (.bin .add 20 (.reg 15) (.lit 1)) 16 16,
   .step (.store 5 (.reg 1) (.reg 20)) 17 24,
   .step (.pack 13 [3, 4]) 18 18,
   .step (.sput 6 (.reg 14) 13) 19 21,
   .step (.pack 0 [5, 6, 7, 8, 9, 10, 11, 12]) 20 20,
   .ret true,
   .step (.unpack 13 [3, 4]) 22 22,
   .step (.pack 0 [5, 6, 7, 8, 9, 10, 11, 12]) 23 23,
   .ret false,
   .step (.pack 0 [5, 6, 7, 8, 9, 10, 11, 12]) 25 25,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Pages.Uses p q code 16
def inspect (p : Checked) (q : CheckedProc) := Pages.inspect p q code 16 13

def args (v : Arena) (a i : Nat) (key val : Option Value) := #[some v.object,reg a,reg i,key,val]

structure Inserted (v out : Arena) (a i : Nat) (key val : Value) (j : Nat) : Prop where
  cut : Cut v.toStore key j
  space : Space v
  change : out=updated v out.nodes out.words key val j cut space
  leaf : Filled v.nodes out.nodes a i (pick v)
  ready : Available out

def post (v : Arena) (a i : Nat) (key val : Value) (j : Nat) (m : Memory) : Post :=
  fun b ys after => ∃ u, b=true ∧ ys=args u a i none none ∧ after=m ∧ Inserted v u a i key val j

def opened (v : Arena) (w : Indices) (a i : Nat) (key val : Value) (s : Bank) : Bank
  | 0 => none
  | 1 => reg a
  | 2 => reg i
  | 3 => some key
  | 4 => some val
  | 5 => w.slot
  | 6 => some v.entries
  | 7 => v.links.slot
  | 8 => reg v.root
  | 9 => word v.topNode
  | 10 => word v.freeNode
  | 11 => reg (top v)
  | 12 => reg (free v)
  | 14 => reg (pick v)
  | k => s k

def prepared (v : Arena) (w : Indices) (a i : Nat) (key val : Value) (s : Bank) :=
  ((opened v w a i key val s).set 15 (reg (v.nodes.map a))).set 16 (reg (a+1+i))

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (pc : Nat) (patch : Bank → Bank) (P : Post) :=
  ∀ s, At p pol q 21 pc m (patch s) P

end ViveProofs.Libraries.BTree.Insert.Leaf
