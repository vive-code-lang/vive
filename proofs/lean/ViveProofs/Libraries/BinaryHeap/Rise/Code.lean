-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Delegate
import ViveProofs.Libraries.BinaryHeap.Compare

namespace ViveProofs.Libraries.BinaryHeap.Rise

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
open StructuralKeys (Plan)

def code (compare : String) : List Instr :=
  [.step (.cmp .lt (.lit 0) (.reg 1)) 1 12,
   .step (.bin .sub 3 (.lit 1) (.lit 0)) 2 2,
   .step (.bin .sub 4 (.reg 1) (.reg 3)) 3 3,
   .step (.bin .shr 2 (.reg 4) (.lit 1)) 4 4,
   .step (.borrow 5 0 ⟨false,[]⟩) 5 5,
   .step (.clear 6) 6 6,
   .step (.call compare [] [5, 2, 1, 6] []) 14 15,
   .step (.cmp .eq (.reg 6) (.lit 0)) 9 8,
   .jump 12,
   .step (.swap 0 (.reg 1) (.reg 2)) 10 13,
   .step (.set 1 (.reg 2)) 11 11,
   .jump 0,
   .ret true,
   .ret false,
   .step (.endLoans [5]) 7 7,
   .step (.endLoans [5]) 13 13]

abbrev Layout (p : Checked) (q : CheckedProc) (k : Plan) := Delegate p q code 5 (fun q => Compare.Layout p q k)
def inspect (p : Checked) (q : CheckedProc) (k : Plan) := delegate p q 6 code 5 (fun q => Compare.inspect p q k)

def args (cap : Nat) (xs : Storage) (i : Nat) := #[some (.buffer cap xs),reg i]
def active (cap : Nat) (xs : Storage) (i : Nat) (b : Bank) := (b.set 0 (some (.buffer cap xs))).set 1 (reg i)
def result (key : Plan) (cap n : Nat) (xs : Storage) (m : Memory) : Post := fun b fields after =>
  ∃ ys i, b=true ∧ fields=args cap ys i ∧ after=m ∧ Repaired key n xs ys

def parent (i : Nat) := (i-1)/2
theorem child (hi : 0<i) : Child (parent i) i := by unfold Child parent;omega

end ViveProofs.Libraries.BinaryHeap.Rise
