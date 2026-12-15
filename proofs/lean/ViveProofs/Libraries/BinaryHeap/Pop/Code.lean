-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.End
import ViveProofs.Libraries.BinaryHeap.Rise.Worker
import ViveProofs.Libraries.IndexedSort.Records
import ViveProofs.Libraries.IndexedSort.Arithmetic

namespace ViveProofs.Libraries.BinaryHeap.Pop

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
open StructuralKeys (Plan)

def code (cmp up : String) : List Instr :=
  [.step (.unpack 0 [2]) 1 1,
   .step (.len 3 2) 2 2,
   .step (.cmp .eq (.reg 3) (.lit 0)) 3 5,
   .step (.pack 0 [2]) 4 4,
   .ret false,
   .step (.bin .sub 3 (.reg 3) (.lit 1)) 6 6,
   .step (.swap 2 (.lit 0) (.reg 3)) 7 28,
   .step (.take 2 1) 11 8,
   .step (.swap 2 (.lit 0) (.reg 3)) 9 9,
   .step (.pack 0 [2]) 10 10,
   .ret false,
   .step (.set 4 (.lit 0)) 12 12,
   .step (.divmod 6 10 (.reg 3) (.lit 2)) 13 13,
   .step (.cmp .lt (.reg 4) (.reg 6)) 14 25,
   .step (.bin .mul 7 (.lit 2) (.reg 4)) 15 15,
   .step (.bin .add 5 (.reg 7) (.lit 1)) 16 16,
   .step (.bin .add 8 (.reg 5) (.lit 1)) 17 17,
   .step (.cmp .lt (.reg 8) (.reg 3)) 18 22,
   .step (.clear 9) 19 19,
   .step (.borrow 11 2 ⟨false,[]⟩) 20 20,
   .step (.call cmp [] [11, 5, 8, 9] []) 30 31,
   .step (.select .eq 5 (.reg 9) (.lit 0) (.reg 8) (.reg 5)) 22 22,
   .step (.swap 2 (.reg 4) (.reg 5)) 23 22,
   .step (.set 4 (.reg 5)) 24 24,
   .jump 12,
   .step (.call up [] [2, 4] []) 26 25,
   .step (.pack 0 [2]) 27 27,
   .ret true,
   .step (.pack 0 [2]) 29 29,
   .ret false,
   .step (.endLoans [11]) 21 21,
   .step (.endLoans [11]) 18 18]

structure Layout (p : Checked) (q : CheckedProc) (key : Plan) where
  compare : Target p
  climb : Target p
  rank : Compare.Layout p compare.proc key
  rise : Rise.Layout p climb.proc key
  body : Body q (code compare.name climb.name) 10

def inspect (p : Checked) (q : CheckedProc) (key : Plan) : Option (Layout p q key) := do
  let a ← target p q 20
  let b ← target p q 25
  return ⟨a,b,←Compare.inspect p a.proc key,←Rise.inspect p b.proc key,(←body? q (code a.name b.name) 10).down⟩

def args (cap : Nat) (xs : Storage) (x : Option Value) := #[some (object cap xs),x]

inductive Outcome (key : Plan) (xs : Storage) : Bool → Storage → Option Value → Prop where
  | empty (no : xs.size=0) : Outcome key xs false xs none
  | root (live : 0<xs.size) (repair : Repaired key (xs.size-1) (rest xs live) out) :
      Outcome key xs true out (some (contents xs 0))

def post (key : Plan) (cap : Nat) (xs : Storage) (m : Memory) : Post := fun ok fields after =>
  ∃ out x, fields=args cap out x ∧ after=m ∧ Outcome key xs ok out x

theorem Outcome.ordered (h : Outcome key xs ok out x) (s : Ordered key xs) : Ordered key out := by
  cases h with
  | empty _ => exact s
  | root lo repair => rw [←remaining lo] at repair;exact repair.ordered

def active (cap : Nat) (xs : Storage) (x : Value) (n i : Nat) (b : Bank) :=
  let b := ((b.set 0 none).set 1 (some x)).set 2 (some (.buffer cap xs))
  (b.set 3 (reg n)).set 4 (reg i)

def picked (cap : Nat) (xs : Storage) (x : Value) (n i j : Nat) (b : Bank) :=
  (active cap xs x n i b).set 5 (reg j)

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (P : Post)
    (pc : Nat) (patch : Bank → Bank) := ∀ s, At p pol q 12 pc m (patch s) P

end ViveProofs.Libraries.BinaryHeap.Pop
