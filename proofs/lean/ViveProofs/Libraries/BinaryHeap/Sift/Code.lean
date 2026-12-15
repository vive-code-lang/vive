-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Delegate
import ViveProofs.Libraries.BinaryHeap.Compare
import ViveProofs.Libraries.IndexedSort.Arithmetic

namespace ViveProofs.Libraries.BinaryHeap

open Vive.Core Reference Library IndexedSort
open Resident (Storage contents)
open StructuralKeys (Plan)

abbrev window (xs : Storage) (base : Nat) := shift (contents xs) base

/-- A subrange algorithm also preserves the unvisited prefix. -/
structure Change (k : Plan) (base : Nat) (xs ys : Storage) : Prop where
  size : ys.size=xs.size
  ready : Ready k ys
  before : Before (contents xs) (contents ys) base

theorem Change.same (a : Ready k xs) : Change k b xs xs := ⟨rfl,a,.refl⟩
theorem Change.trans (a : Change k b xs ys) (c : Change k b ys zs) : Change k b xs zs :=
  ⟨c.size.trans a.size,c.ready,fun _ lo => (a.before _ lo).trans (c.before _ lo)⟩

theorem Change.exchange (a : Ready k xs) (lo : i+b<xs.size) (hi : j+b<xs.size) :
    Change k b xs (xs.swap (i+b) (j+b)) := by
  refine ⟨by simp,a.swap lo hi,?_⟩
  rw [Resident.Window.contents_swap lo hi]
  exact fun _ low => (swap_away (by omega) (by omega)).symm

theorem window_swap (xs : Storage) (lo : i+b<xs.size) (hi : j+b<xs.size) :
    window (xs.swap (i+b) (j+b)) b=IndexedSort.swap (window xs b) i j := by
  unfold window
  rw [Resident.Window.contents_swap lo hi,shift_swap]

theorem offset (b i : Nat) : b.toUInt64+i.toUInt64=(i+b).toUInt64 := by rw [add,Nat.add_comm]

namespace Sift

def code (compare : String) : List Instr :=
  [.step (.set 4 (.reg 2)) 1 1,
   .step (.bin .shr 5 (.reg 3) (.lit 1)) 2 2,
   .step (.cmp .lt (.reg 4) (.reg 5)) 3 24,
   .step (.bin .shl 6 (.reg 4) (.lit 1)) 4 4,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 5 5,
   .step (.bin .add 7 (.reg 6) (.lit 1)) 6 6,
   .step (.bin .add 8 (.reg 1) (.reg 6)) 7 7,
   .step (.cmp .lt (.reg 7) (.reg 3)) 8 15,
   .step (.bin .add 9 (.reg 1) (.reg 7)) 9 9,
   .step (.clear 10) 10 10,
   .step (.borrow 13 0 ⟨false,[]⟩) 11 11,
   .step (.call compare [] [13, 8, 9, 10] []) 26 27,
   .step (.cmp .eq (.reg 10) (.lit 0)) 13 15,
   .step (.set 6 (.reg 7)) 14 14,
   .step (.set 8 (.reg 9)) 15 15,
   .step (.bin .add 11 (.reg 1) (.reg 4)) 16 16,
   .step (.clear 12) 17 17,
   .step (.borrow 14 0 ⟨false,[]⟩) 18 18,
   .step (.call compare [] [14, 11, 8, 12] []) 28 29,
   .step (.cmp .eq (.reg 12) (.lit 0)) 21 20,
   .jump 24,
   .step (.swap 0 (.reg 11) (.reg 8)) 22 25,
   .step (.set 4 (.reg 6)) 23 23,
   .jump 2,
   .ret true,
   .ret false,
   .step (.endLoans [13]) 12 12,
   .step (.endLoans [13]) 25 25,
   .step (.endLoans [14]) 19 19,
   .step (.endLoans [14]) 25 25]

abbrev Layout (p : Checked) (q : CheckedProc) (k : Plan) := Delegate p q code 11 (fun q => Compare.Layout p q k)
def inspect (p : Checked) (q : CheckedProc) (k : Plan) := delegate p q 11 code 11 (fun q => Compare.inspect p q k)

def args (cap : Nat) (xs : Storage) (b start n : Nat) := #[some (.buffer cap xs),reg b,reg start,reg n]
def input (cap : Nat) (xs : Storage) (b start n : Nat) (s : Bank) :=
  (((s.set 0 (some (.buffer cap xs))).set 1 (reg b)).set 2 (reg start)).set 3 (reg n)
def active (cap : Nat) (xs : Storage) (b start n i : Nat) (s : Bank) :=
  ((input cap xs b start n s).set 4 (reg i)).set 5 (reg (n/2))
def picked (cap : Nat) (xs : Storage) (b start n i j : Nat) (s : Bank) :=
  ((active cap xs b start n i s).set 6 (reg j)).set 8 (reg (j+b))

def result (k : Plan) (cap : Nat) (xs : Storage) (b start n : Nat) (m : Memory) : Post := fun ok fields after =>
  ∃ out, ok=true ∧ fields=args cap out b start n ∧ after=m ∧ Change k b xs out ∧
    IndexedSort.Sift k.order n (window xs b) start true (window out b)

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (P : Post)
    (pc : Nat) (patch : Bank → Bank) := ∀ s, At p pol q 15 pc m (patch s) P

end Sift
end ViveProofs.Libraries.BinaryHeap
