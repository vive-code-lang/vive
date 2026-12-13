-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.Access
import ViveProofs.Libraries.Resident.Workers.Partition
import ViveProofs.Libraries.Resident.Workers.Insertion

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Unstable

abbrev siftBody := IndexedSort.siftBody [0,1,2,3] [0,1,2]

abbrev heapBody := IndexedSort.heapBody [0,1,2,3] [0,1,2]

abbrev quickBody := IndexedSort.quickBody [0,1,2,3]

abbrev directionBody := IndexedSort.directionBody [0,1]

def candidateBody (cmp : String) : List Instr :=
  [.step (.cmp .le (.lit 32) (.reg 4)) 1 18,
   .step (.bin .sub 6 (.reg 4) (.lit 1)) 2 2,
   .step (.bin .shr 7 (.reg 6) (.lit 3)) 3 3,
   .step (.set 8 (.lit 0)) 4 4,
   .step (.set 9 (.reg 7)) 5 5,
   .step (.set 10 (.lit 0)) 6 6,
   .step (.call cmp [] [0, 1, 2, 3, 8, 9, 11] []) 7 20,
   .step (.cmp .eq (.reg 11) (.lit 0)) 18 8,
   .step (.select .eq 10 (.reg 11) (.lit 2) (.lit 1) (.reg 10)) 9 9,
   .step (.drop 11) 10 10,
   .step (.cmp .eq (.reg 9) (.reg 6)) 16 11,
   .step (.set 8 (.reg 9)) 12 12,
   .step (.bin .sub 12 (.reg 6) (.reg 9)) 13 13,
   .step (.select .lt 12 (.reg 12) (.reg 7) (.reg 12) (.reg 7)) 14 14,
   .step (.bin .add 9 (.reg 9) (.reg 12)) 15 15,
   .jump 6,
   .step (.set 5 (.reg 10)) 17 17,
   .ret true,
   .step (.set 5 (.lit 0)) 19 19,
   .ret true,
   .ret false]

def code (direction candidate insertion quick : String) : List Instr :=
  [.step (.set 12 (.lit 1)) 1 1,
   .step (.set 8 (.reg 2)) 2 2,
   .step (.openSlice 4 0 (.reg 1) (.reg 2)) 3 24,
   .step (.call direction [] [4, 3, 8, 5] []) 4 23,
   .step (.drop 4) 5 5,
   .step (.cmp .eq (.reg 5) (.lit 0)) 22 6,
   .step (.cmp .eq (.reg 5) (.lit 1)) 7 9,
   .step (.reverseRange 0 (.reg 1) (.reg 2)) 8 24,
   .ret true,
   .step (.call candidate [] [0, 1, 2, 3, 8, 7] []) 10 24,
   .step (.cmp .eq (.reg 7) (.lit 0)) 12 11,
   .step (.reverseRange 0 (.reg 1) (.reg 2)) 12 24,
   .step (.set 9 (.lit 0)) 13 13,
   .step (.call insertion [] [0, 1, 2, 3, 9, 8, 12, 6] []) 14 24,
   .step (.cmp .eq (.reg 6) (.lit 1)) 22 15,
   .step (.set 10 (.reg 8)) 16 16,
   .step (.set 11 (.lit 0)) 17 17,
   .step (.cmp .lt (.lit 1) (.reg 10)) 18 21,
   .step (.bin .shr 10 (.reg 10) (.lit 1)) 19 19,
   .step (.bin .add 11 (.reg 11) (.lit 2)) 20 20,
   .jump 17,
   .step (.call quick [] [0, 1, 2, 3, 9, 8, 11] []) 22 24,
   .ret true,
   .step (.drop 4) 24 24,
   .ret false]

structure Workers (p : Checked) where
  engine : Engine p
  quick : Target p
  heap : Target p
  sift : Target p
  direction : Target p
  candidate : Target p

structure Layout (p : Checked) (q : CheckedProc) extends Workers p where
  sift_ : Body sift.proc (siftBody engine.compareAt.name engine.swapAt.name) 8
  heap_ : Body heap.proc (heapBody sift.name engine.swapAt.name) 5
  quick_ : Body quick.proc
    (quickBody engine.tuning.leaf.name engine.partition.name quick.name engine.insertion.name heap.name) 10
  direction_ : Body direction.proc (directionBody engine.child.shared.name) 3
  candidate_ : Body candidate.proc (candidateBody engine.compareAt.name) 7
  body : Body q (code direction.name candidate.name engine.insertion.name quick.name) 9

private def workers? (p : Checked) (q : CheckedProc) : Option (Workers p) := do
  let quick ← target p q 21
  let heap ← target p quick.proc 24
  let sift ← target p heap.proc 5
  let leaf ← target p quick.proc 5
  let partition ← target p quick.proc 8
  let insertion ← target p q 13
  let engine ← engine? p leaf insertion partition
  let direction ← target p q 3
  let candidate ← target p q 9
  return ⟨engine,quick,heap,sift,direction,candidate⟩

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let h ← workers? p q
  let e := h.engine
  let sift ← body? h.sift.proc (siftBody e.compareAt.name e.swapAt.name) 8
  let heap ← body? h.heap.proc (heapBody h.sift.name e.swapAt.name) 5
  let quick ← body? h.quick.proc (quickBody e.tuning.leaf.name e.partition.name h.quick.name e.insertion.name h.heap.name) 10
  let direction ← body? h.direction.proc (directionBody e.child.shared.name) 3
  let candidate ← body? h.candidate.proc (candidateBody e.compareAt.name) 7
  let body ← body? q (code h.direction.name h.candidate.name e.insertion.name h.quick.name) 9
  return ⟨h,sift.down,heap.down,quick.down,direction.down,candidate.down,body.down⟩

structure Result (w : Window) (xs ys : Storage) (lo hi : Nat) (ok : Bool) : Prop where
  valid : w.Valid ys
  may : ok = false → w.mayRefuse
  range : ResultRange w.order lo hi (w.read xs) ok (w.read ys)

def post (w : Window) (m : Memory) (args : Storage → Slots) (lo hi : Nat) (xs : Storage) : Post :=
  output m args fun ok ys => Result w xs ys lo hi ok

end Unstable

end ViveProofs.Libraries.Resident
