-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Sift.Worker
import ViveProofs.Libraries.Resident.Transfers

namespace ViveProofs.Libraries.BinaryHeap.Range

open Vive.Core Reference Library IndexedSort
open Resident (Storage)
open StructuralKeys (Plan)

def buildCode (sift : String) : List Instr :=
  [.step (.bin .shr 3 (.reg 2) (.lit 1)) 1 1,
   .step (.cmp .eq (.reg 3) (.lit 0)) 5 2,
   .step (.bin .sub 3 (.reg 3) (.lit 1)) 3 3,
   .step (.call sift [] [0, 1, 3, 2] []) 4 6,
   .jump 1,
   .ret true,
   .ret false]
def drainCode (sift : String) : List Instr :=
  [.step (.set 3 (.lit 0)) 1 1,
   .step (.cmp .lt (.lit 1) (.reg 2)) 2 7,
   .step (.bin .sub 2 (.reg 2) (.lit 1)) 3 3,
   .step (.bin .add 4 (.reg 1) (.reg 2)) 4 4,
   .step (.swap 0 (.reg 1) (.reg 4)) 5 8,
   .step (.call sift [] [0, 1, 3, 2] []) 6 8,
   .jump 1,
   .ret true,
   .ret false]

abbrev Build (p : Checked) (q : CheckedProc) (k : Plan) := Delegate p q buildCode 1 (fun q => Sift.Layout p q k)
abbrev Drain (p : Checked) (q : CheckedProc) (k : Plan) := Delegate p q drainCode 2 (fun q => Sift.Layout p q k)
def build? (p : Checked) (q : CheckedProc) (k : Plan) := delegate p q 3 buildCode 1 (fun q => Sift.inspect p q k)
def drain? (p : Checked) (q : CheckedProc) (k : Plan) := delegate p q 5 drainCode 2 (fun q => Sift.inspect p q k)

def args (cap : Nat) (xs : Storage) (b n : Nat) := #[some (.buffer cap xs),reg b,reg n]
def input (cap : Nat) (xs : Storage) (b n : Nat) (s : Bank) :=
  ((s.set 0 (some (.buffer cap xs))).set 1 (reg b)).set 2 (reg n)
def active (cap : Nat) (xs : Storage) (b n i : Nat) (s : Bank) := (input cap xs b n s).set 3 (reg i)

def built (k : Plan) (cap : Nat) (xs : Storage) (b n : Nat) (m : Memory) : Post := fun ok fields after =>
  ∃ out, ok=true ∧ fields=args cap out b n ∧ after=m ∧ Change k b xs out ∧
    Construct k.order n (n/2) (window xs b) true (window out b)

def drained (k : Plan) (cap : Nat) (xs : Storage) (b n : Nat) (m : Memory) : Post := fun ok fields after =>
  ∃ out, ok=true ∧ fields=args cap out b (min n 1) ∧ after=m ∧ Change k b xs out ∧
    Extract k.order n (window xs b) true (window out b)

end ViveProofs.Libraries.BinaryHeap.Range
