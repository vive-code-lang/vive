-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Chain.Model

namespace ViveProofs.Libraries.BTree.Divide.Chain

open Vive.Core Reference Library IndexedSort Traversal
open Resident.Stable (Indices)
variable {v : Arena}

def code (advance : String) : List Instr :=
  [.step (.set 11 (.lit 0)) 1 1,
   .step (.set 6 (.lit 0)) 2 2,
   .step (.set 7 (.reg 4)) 3 3,
   .step (.set 8 (.lit 0)) 4 4,
   .step (.cmp .lt (.reg 8) (.reg 4)) 5 12,
   .step (.clear 10) 6 6,
   .step (.call advance [] [0,1,2,11,10] []) 7 14,
   .step (.set 9 (.reg 10)) 8 8,
   .step (.store 3 (.reg 10) (.reg 6)) 9 14,
   .step (.bin .add 6 (.reg 10) (.lit 1)) 10 10,
   .step (.bin .add 8 (.reg 8) (.lit 1)) 11 11,
   .jump 4,
   .step (.set 5 (.reg 6)) 13 13,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 6 (Advance.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 6 code 6 (Advance.inspect p)

def args (x : Slice v) (s : Tape) (w : Indices) (head : Option Value) :=
  #[ref v.table,s.path.slot,reg s.used,w.slot,reg x.n,head]

def post (x : Slice v) (size : Nat) (s : Tape) (w : Indices) (m : Memory) : Post := fun ok ys mem =>
  ∃ out links, ok=true ∧ ys=args x out links (reg (x.prev x.n)) ∧ mem=m ∧
    (region v size).Ready out (x.start+x.n) ∧ s.path.Same out.path ∧ x.Edits w links x.n

def start (x : Slice v) (s : Tape) (w : Indices) (b : Bank) :=
  let b := ((b.set 0 (ref v.table)).set 1 s.path.slot).set 2 (reg s.used)
  ((b.set 3 w.slot).set 4 (reg x.n)).set 5 none

def active (x : Slice v) (s : Tape) (w : Indices) (i : Nat) (b : Bank) :=
  ((((start x s w b).set 11 (reg 0)).set 6 (reg (x.prev i))).set 7 (reg x.n)).set 8 (reg i)

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (P : Post)
    (pc : Nat) (patch : Bank → Bank) := ∀ s, At p pol q 12 pc m (patch s) P

end ViveProofs.Libraries.BTree.Divide.Chain
