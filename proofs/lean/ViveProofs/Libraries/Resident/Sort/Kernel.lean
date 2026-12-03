-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Sort.Access
import ViveProofs.Libraries.Resident.Workers.Partition
import ViveProofs.Libraries.Resident.Workers.Insertion

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

namespace Unstable

def siftBody (cmp exchange : String) : List Instr :=
  [.step (.set 15 (.reg 4)) 1 1,
   .step (.set 16 (.reg 5)) 2 2,
   .step (.set 17 (.reg 6)) 3 3,
   .step (.set 8 (.reg 5)) 4 4,
   .step (.bin .shr 9 (.reg 6) (.lit 1)) 5 5,
   .step (.cmp .lt (.reg 8) (.reg 9)) 6 24,
   .step (.bin .shl 10 (.reg 8) (.lit 1)) 7 7,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 8 8,
   .step (.bin .add 11 (.reg 10) (.lit 1)) 9 9,
   .step (.cmp .lt (.reg 11) (.reg 6)) 10 16,
   .step (.bin .add 12 (.reg 4) (.reg 10)) 11 11,
   .step (.bin .add 13 (.reg 4) (.reg 11)) 12 12,
   .step (.call cmp [] [0, 1, 2, 3, 12, 13, 7] []) 13 25,
   .step (.cmp .eq (.reg 7) (.lit 0)) 14 15,
   .step (.set 10 (.reg 11)) 15 15,
   .step (.drop 7) 16 16,
   .step (.bin .add 14 (.reg 4) (.reg 8)) 17 17,
   .step (.bin .add 12 (.reg 4) (.reg 10)) 18 18,
   .step (.call cmp [] [0, 1, 2, 3, 14, 12, 7] []) 19 25,
   .step (.cmp .eq (.reg 7) (.lit 0)) 20 24,
   .step (.drop 7) 21 21,
   .step (.call exchange [] [0, 1, 2, 14, 12] []) 22 25,
   .step (.set 8 (.reg 10)) 23 23,
   .jump 5,
   .ret true,
   .ret false]

def heapBody (sift exchange : String) : List Instr :=
  [.step (.set 11 (.reg 4)) 1 1,
   .step (.set 12 (.reg 5)) 2 2,
   .step (.bin .sub 6 (.reg 5) (.reg 4)) 3 3,
   .step (.bin .shr 7 (.reg 6) (.lit 1)) 4 4,
   .step (.set 8 (.lit 0)) 5 5,
   .step (.cmp .eq (.reg 7) (.lit 0)) 9 6,
   .step (.bin .sub 7 (.reg 7) (.lit 1)) 7 7,
   .step (.call sift [] [0, 1, 2, 3, 11, 7, 6] []) 8 17,
   .jump 5,
   .step (.set 9 (.reg 6)) 10 10,
   .step (.cmp .lt (.lit 1) (.reg 9)) 11 16,
   .step (.bin .sub 9 (.reg 9) (.lit 1)) 12 12,
   .step (.bin .add 10 (.reg 11) (.reg 9)) 13 13,
   .step (.call exchange [] [0, 1, 2, 11, 10] []) 14 17,
   .step (.call sift [] [0, 1, 2, 3, 11, 8, 9] []) 15 17,
   .jump 10,
   .ret true,
   .ret false]

def quickBody (leaf partition quick insertion heap : String) : List Instr :=
  [.step (.set 19 (.lit 0)) 1 1,
   .step (.set 16 (.reg 4)) 2 2,
   .step (.set 17 (.reg 5)) 3 3,
   .step (.set 18 (.reg 6)) 4 4,
   .step (.set 10 (.reg 4)) 5 5,
   .step (.set 11 (.reg 5)) 6 6,
   .step (.set 12 (.reg 6)) 7 7,
   .step (.bin .sub 13 (.reg 11) (.reg 10)) 8 8,
   .step (.call leaf [] [13] []) 25 9,
   .step (.cmp .eq (.reg 12) (.lit 0)) 27 10,
   .step (.bin .sub 12 (.reg 12) (.lit 1)) 11 11,
   .step (.call partition [] [0, 1, 2, 3, 10, 11, 7, 8] []) 12 29,
   .step (.bin .sub 14 (.reg 7) (.reg 10)) 13 13,
   .step (.bin .sub 15 (.reg 11) (.reg 8)) 14 14,
   .step (.cmp .lt (.reg 14) (.reg 15)) 15 19,
   .step (.cmp .lt (.lit 1) (.reg 14)) 16 17,
   .step (.call quick [] [0, 1, 2, 3, 10, 7, 12] []) 17 29,
   .step (.set 10 (.reg 8)) 18 18,
   .jump 22,
   .step (.cmp .lt (.lit 1) (.reg 15)) 20 21,
   .step (.call quick [] [0, 1, 2, 3, 8, 11, 12] []) 21 29,
   .step (.set 11 (.reg 7)) 22 22,
   .step (.drop 7) 23 23,
   .step (.drop 8) 24 24,
   .jump 7,
   .step (.call insertion [] [0, 1, 2, 3, 10, 11, 19, 9] []) 26 29,
   .ret true,
   .step (.call heap [] [0, 1, 2, 3, 10, 11] []) 28 29,
   .ret true,
   .ret false]

def directionBody (shared : String) : List Instr :=
  [.step (.set 7 (.reg 2)) 1 1,
   .step (.set 4 (.lit 1)) 2 2,
   .step (.cmp .lt (.reg 4) (.reg 2)) 3 22,
   .step (.bin .sub 5 (.reg 4) (.lit 1)) 4 4,
   .step (.call shared [] [0, 1, 5, 4, 6] []) 5 28,
   .step (.bin .add 4 (.reg 4) (.lit 1)) 6 6,
   .step (.cmp .eq (.reg 6) (.lit 1)) 7 9,
   .step (.drop 6) 8 8,
   .jump 2,
   .step (.cmp .eq (.reg 6) (.lit 0)) 10 16,
   .step (.drop 6) 11 11,
   .step (.cmp .lt (.reg 4) (.reg 2)) 12 22,
   .step (.bin .sub 5 (.reg 4) (.lit 1)) 13 13,
   .step (.call shared [] [0, 1, 5, 4, 6] []) 14 28,
   .step (.bin .add 4 (.reg 4) (.lit 1)) 15 15,
   .step (.cmp .eq (.reg 6) (.lit 2)) 26 10,
   .step (.drop 6) 17 17,
   .step (.cmp .lt (.reg 4) (.reg 2)) 18 24,
   .step (.bin .sub 5 (.reg 4) (.lit 1)) 19 19,
   .step (.call shared [] [0, 1, 5, 4, 6] []) 20 28,
   .step (.bin .add 4 (.reg 4) (.lit 1)) 21 21,
   .step (.cmp .eq (.reg 6) (.lit 0)) 26 16,
   .step (.set 3 (.lit 0)) 23 23,
   .ret true,
   .step (.set 3 (.lit 1)) 25 25,
   .ret true,
   .step (.set 3 (.lit 2)) 27 27,
   .ret true,
   .ret false]

def candidateBody (cmp : String) : List Instr :=
  [.step (.set 13 (.reg 4)) 1 1,
   .step (.cmp .le (.lit 32) (.reg 4)) 2 19,
   .step (.bin .sub 6 (.reg 4) (.lit 1)) 3 3,
   .step (.bin .shr 7 (.reg 6) (.lit 3)) 4 4,
   .step (.set 8 (.lit 0)) 5 5,
   .step (.set 9 (.reg 7)) 6 6,
   .step (.set 10 (.lit 0)) 7 7,
   .step (.call cmp [] [0, 1, 2, 3, 8, 9, 11] []) 8 21,
   .step (.cmp .eq (.reg 11) (.lit 0)) 19 9,
   .step (.select .eq 10 (.reg 11) (.lit 2) (.lit 1) (.reg 10)) 10 10,
   .step (.drop 11) 11 11,
   .step (.cmp .eq (.reg 9) (.reg 6)) 17 12,
   .step (.set 8 (.reg 9)) 13 13,
   .step (.bin .sub 12 (.reg 6) (.reg 9)) 14 14,
   .step (.select .lt 12 (.reg 12) (.reg 7) (.reg 12) (.reg 7)) 15 15,
   .step (.bin .add 9 (.reg 9) (.reg 12)) 16 16,
   .jump 7,
   .step (.set 5 (.reg 10)) 18 18,
   .ret true,
   .step (.set 5 (.lit 0)) 20 20,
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
  sift_ : Body sift.proc (siftBody engine.compareAt.name engine.swapAt.name) 11
  heap_ : Body heap.proc (heapBody sift.name engine.swapAt.name) 7
  quick_ : Body quick.proc
    (quickBody engine.tuning.leaf.name engine.partition.name quick.name engine.insertion.name heap.name) 13
  direction_ : Body direction.proc (directionBody engine.child.shared.name) 4
  candidate_ : Body candidate.proc (candidateBody engine.compareAt.name) 8
  body : Body q (code direction.name candidate.name engine.insertion.name quick.name) 9

private def workers? (p : Checked) (q : CheckedProc) : Option (Workers p) := do
  let quick ← target p q 21
  let heap ← target p quick.proc 27
  let sift ← target p heap.proc 7
  let leaf ← target p quick.proc 8
  let partition ← target p quick.proc 11
  let insertion ← target p q 13
  let engine ← engine? p leaf insertion partition
  let direction ← target p q 3
  let candidate ← target p q 9
  return ⟨engine,quick,heap,sift,direction,candidate⟩

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let h ← workers? p q
  let e := h.engine
  let sift ← body? h.sift.proc (siftBody e.compareAt.name e.swapAt.name) 11
  let heap ← body? h.heap.proc (heapBody h.sift.name e.swapAt.name) 7
  let quick ← body? h.quick.proc (quickBody e.tuning.leaf.name e.partition.name h.quick.name e.insertion.name h.heap.name) 13
  let direction ← body? h.direction.proc (directionBody e.child.shared.name) 4
  let candidate ← body? h.candidate.proc (candidateBody e.compareAt.name) 8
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
