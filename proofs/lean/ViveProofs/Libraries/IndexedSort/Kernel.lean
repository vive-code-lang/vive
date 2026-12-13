-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Fragments
import ViveProofs.Libraries.IndexedSort.Target

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

structure Helpers (p : Checked) where
  leaf : Target p
  insertion : Target p
  direction : Target p
  quick : Target p
  partition : Target p
  pivot : Target p
  heap : Target p
  sift : Target p
  cmp : Target p
  reference : Target p
  shape : ObjectShape
  swapAt : Target p
  credit : Target p
  scale : Target p

private def nestedTargets? (caller : Target p) (site nested : Nat) : Option (Target p × Target p) := do
  let worker ← target p caller.proc site
  let child ← target p worker.proc nested
  return (worker,child)

private def comparison? (direction : Target p) : Option (Target p × Target p × ObjectShape) := do
  let (cmp,reference) ← nestedTargets? direction 3 5
  let .step (.object (.read _ _ _ shape)) .. ← cmp.proc.code[0]? | none
  return (cmp,reference,shape)

def helpers? (p : Checked) (q : CheckedProc) : Option (Helpers p) := do
  let leaf ← target p q 4
  let insertion ← target p q 5
  let direction ← target p q 7
  let quick ← target p q 29
  let (partition,pivot) ← nestedTargets? quick 8 4
  let (heap,sift) ← nestedTargets? quick 24 5
  let (cmp,reference,shape) ← comparison? direction
  let swapAt ← target p q 17
  let (credit,scale) ← nestedTargets? insertion 10 1
  return ⟨leaf,insertion,direction,quick,partition,pivot,heap,sift,cmp,reference,shape,swapAt,credit,scale⟩

def sortCode (h : Helpers p) : List Instr :=
  [.step (.set 13 (.lit 0)) 1 1,
   .step (.set 14 (.lit 1)) 2 2,
   .step (.len 1 0) 3 3,
   .step (.set 2 (.lit 0)) 4 4,
   .step (.call h.leaf.name [] [1] []) 5 7,
   .step (.call h.insertion.name [] [0, 2, 1, 13, 3] []) 6 31,
   .ret true,
   .step (.call h.direction.name [] [0, 1, 4] []) 8 31,
   .step (.cmp .eq (.reg 4) (.lit 0)) 9 10,
   .ret true,
   .step (.cmp .eq (.reg 4) (.lit 1)) 11 21,
   .step (.bin .sub 5 (.reg 1) (.lit 1)) 12 12,
   .step (.bin .shr 6 (.reg 1) (.lit 1)) 13 13,
   .step (.set 8 (.lit 0)) 14 14,
   .step (.cmp .lt (.reg 8) (.reg 6)) 15 20,
   .step (.set 7 (.reg 8)) 16 16,
   .step (.bin .sub 9 (.reg 5) (.reg 8)) 17 17,
   .step (.call h.swapAt.name [] [0, 7, 9] []) 18 31,
   .step (.bin .add 8 (.reg 8) (.lit 1)) 19 19,
   .jump 14,
   .ret true,
   .step (.call h.insertion.name [] [0, 2, 1, 14, 10] []) 22 31,
   .step (.cmp .eq (.reg 10) (.lit 1)) 30 23,
   .step (.set 11 (.reg 1)) 24 24,
   .step (.set 12 (.lit 0)) 25 25,
   .step (.cmp .lt (.lit 1) (.reg 11)) 26 29,
   .step (.bin .shr 11 (.reg 11) (.lit 1)) 27 27,
   .step (.bin .add 12 (.reg 12) (.lit 2)) 28 28,
   .jump 25,
   .step (.call h.quick.name [] [0, 2, 1, 12] []) 30 31,
   .ret true,
   .ret false]

def leafBody (scale : String) : List Instr :=
  [.step (.set 3 (.reg 0)) 1 1,
   .step (.call scale [] [1] []) 2 5,
   .step (.bin .shl 2 (.lit 1) (.reg 1)) 3 3,
   .step (.cmp .le (.reg 0) (.reg 2)) 4 5,
   .ret true,
   .ret false]

def leafCode (h : Helpers p) := leafBody h.scale.name

def scaleCode : List Instr :=
  [.step (.set 0 (.lit 4)) 1 1,
   .ret true]

def cmpCode (sh : ObjectShape) (callee : String) : List Instr :=
  [.step (.object (.read 4 0 (.reg 1) sh)) 1 7,
   .step (.object (.read 5 0 (.reg 2) sh)) 2 7,
   .step (.borrow 6 4 { indirect := false, fieldsRev := [] }) 3 3,
   .step (.borrow 7 5 { indirect := false, fieldsRev := [] }) 4 4,
   .step (.set 3 (.lit 1)) 5 5,
   .step (.call callee [] [6, 7, 3] []) 8 8,
   .ret true,
   .ret false,
   .step (.endLoans [6, 7]) 6 6]

def swapCode (sh : ObjectShape) : List Instr :=
  [.step (.set 5 (.reg 1)) 1 1,
   .step (.set 6 (.reg 2)) 2 2,
   .step (.object (.read 3 0 (.reg 1) sh)) 3 7,
   .step (.object (.read 4 0 (.reg 2) sh)) 4 7,
   .step (.object (.write 0 (.reg 1) 4 sh)) 5 7,
   .step (.object (.write 0 (.reg 2) 3 sh)) 6 7,
   .ret true,
   .ret false]

def insertionCode (h : Helpers p) : List Instr :=
  [.step (.set 5 (.lit 0)) 1 1,
   .step (.bin .add 6 (.reg 1) (.lit 1)) 2 2,
   .step (.cmp .lt (.reg 6) (.reg 2)) 3 33,
   .step (.object (.read 7 0 (.reg 6) h.shape)) 4 35,
   .step (.bin .sub 8 (.reg 6) (.reg 1)) 5 5,
   .step (.set 9 (.lit (if h.shape.plain then 1 else 0))) 6 6,
   .step (.cmp .eq (.reg 9) (.lit 0)) 9 7,
   .step (.bin .add 10 (.reg 8) (.lit 1)) 8 8,
   .jump 12,
   .step (.clear 11) 10 10,
   .step (.call h.credit.name [] [8, 11] []) 11 11,
   .step (.set 10 (.reg 11)) 12 12,
   .step (.set 12 (.reg 6)) 13 13,
   .step (.cmp .lt (.reg 1) (.reg 12)) 14 31,
   .step (.bin .sub 13 (.reg 12) (.lit 1)) 15 15,
   .step (.object (.read 14 0 (.reg 13) h.shape)) 16 35,
   .step (.borrow 15 7 { indirect := false, fieldsRev := [] }) 17 17,
   .step (.borrow 16 14 { indirect := false, fieldsRev := [] }) 18 18,
   .step (.set 17 (.lit 1)) 19 19,
   .step (.call h.reference.name [] [15, 16, 17] []) 36 36,
   .step (.cmp .eq (.reg 17) (.lit 0)) 22 21,
   .jump 31,
   .step (.cmp .eq (.reg 3) (.lit 0)) 26 23,
   .step (.cmp .le (.reg 10) (.reg 5)) 24 26,
   .step (.set 4 (.lit 0)) 25 25,
   .ret true,
   .step (.bin .add 5 (.reg 5) (.reg 3)) 27 27,
   .step (.object (.write 0 (.reg 12) 14 h.shape)) 28 35,
   .step (.object (.write 0 (.reg 13) 7 h.shape)) 29 35,
   .step (.set 12 (.reg 13)) 30 30,
   .jump 13,
   .step (.bin .add 6 (.reg 6) (.lit 1)) 32 32,
   .jump 2,
   .step (.set 4 (.lit 1)) 34 34,
   .ret true,
   .ret false,
   .step (.endLoans [15, 16]) 20 20]

def creditBody (scale : String) : List Instr :=
  [.step (.set 6 (.reg 0)) 1 1,
   .step (.call scale [] [2] []) 2 2,
   .step (.bin .shl 3 (.lit 1) (.reg 2)) 3 3,
   .step (.bin .shr 4 (.reg 3) (.lit 1)) 4 4,
   .step (.bin .shr 5 (.reg 0) (.reg 2)) 5 5,
   .step (.bin .add 1 (.reg 4) (.reg 5)) 6 6,
   .ret true]

def creditCode (h : Helpers p) := creditBody h.scale.name

def directionCode (h : Helpers p) :=
  directionBody [0] h.cmp.name

def quickCode (h : Helpers p) :=
  quickBody [0] h.leaf.name h.partition.name h.quick.name h.insertion.name h.heap.name

def partitionCode (h : Helpers p) : List Instr :=
  [.step (.bin .sub 6 (.reg 2) (.lit 1)) 1 1,
   .step (.bin .sub 8 (.reg 2) (.reg 1)) 2 2,
   .step (.bin .shr 9 (.reg 8) (.lit 1)) 3 3,
   .step (.bin .add 7 (.reg 1) (.reg 9)) 4 4,
   .step (.call h.pivot.name [] [0, 1, 7, 6, 5] []) 5 38] ++
  partitionTail [0] [0] (pivot := 5) (low := 3) (pc := 5) h.swapAt.name h.cmp.name

def pivotCode (h : Helpers p) : List Instr :=
  [.step (.set 8 (.reg 1)) 1 1,
   .step (.set 9 (.reg 2)) 2 2,
   .step (.set 10 (.reg 3)) 3 3,
   .step (.call h.cmp.name [] [0, 8, 9, 5] []) 4 19,
   .step (.cmp .eq (.reg 5) (.lit 2)) 8 5,
   .step (.set 6 (.reg 8)) 6 6,
   .step (.set 7 (.reg 9)) 7 7,
   .jump 10,
   .step (.set 6 (.reg 9)) 9 9,
   .step (.set 7 (.reg 8)) 10 10,
   .step (.drop 5) 11 11,
   .step (.call h.cmp.name [] [0, 7, 10, 5] []) 12 19,
   .step (.cmp .eq (.reg 5) (.lit 2)) 15 13,
   .step (.set 4 (.reg 7)) 14 14,
   .ret true,
   .step (.drop 5) 16 16,
   .step (.call h.cmp.name [] [0, 6, 10, 5] []) 17 19,
   .step (.select .eq 4 (.reg 5) (.lit 2) (.reg 6) (.reg 10)) 18 18,
   .ret true,
   .ret false]

def heapCode (h : Helpers p) :=
  heapBody [0] [0] h.sift.name h.swapAt.name

def siftCode (h : Helpers p) :=
  siftBody [0] [0] h.cmp.name h.swapAt.name

/-- The control workers of the adaptive sort and their exact resolved calls.
    Element comparison and interchange are specified separately. -/
structure Kernel (p : Checked) (q : CheckedProc) where
  h : Helpers p
  sort : Body q (sortCode h) 14
  leaf : Body h.leaf.proc (leafCode h) 3
  scale : Body h.scale.proc scaleCode 0
  insertion : Body h.insertion.proc (insertionCode h) 13
  credit : Body h.credit.proc (creditCode h) 5
  direction : Body h.direction.proc (directionCode h) 3
  quick : Body h.quick.proc (quickCode h) 10
  partition : Body h.partition.proc (partitionCode h) 10
  pivot : Body h.pivot.proc (pivotCode h) 6
  heap : Body h.heap.proc (heapCode h) 5
  sift : Body h.sift.proc (siftCode h) 8

private def quickBodies? [DecidableEq Instr] (h : Helpers p) := do
  let quick ← body? h.quick.proc (quickCode h) 10
  let partition ← body? h.partition.proc (partitionCode h) 10
  let pivot ← body? h.pivot.proc (pivotCode h) 6
  let heap ← body? h.heap.proc (heapCode h) 5
  let sift ← body? h.sift.proc (siftCode h) 8
  return (quick,partition,pivot,heap,sift)

def kernel? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Kernel p q) := do
  let h ← helpers? p q
  let sort ← body? q (sortCode h) 14
  let leaf ← body? h.leaf.proc (leafCode h) 3
  let scale ← body? h.scale.proc scaleCode 0
  let insertion ← body? h.insertion.proc (insertionCode h) 13
  let credit ← body? h.credit.proc (creditCode h) 5
  let direction ← body? h.direction.proc (directionCode h) 3
  let (quick,partition,pivot,heap,sift) ← quickBodies? h
  return ⟨h,sort.down,leaf.down,scale.down,insertion.down,credit.down,direction.down,quick.down,partition.down,pivot.down,heap.down,sift.down⟩

/-- The byte-view and resident-slice workers share an insertion threshold
    and a budget for the initial repair pass. -/
structure Tuning (p : Checked) where
  leaf : Target p
  credit : Target p
  scale : Target p
  leaf_ : Body leaf.proc (leafBody scale.name) 3
  credit_ : Body credit.proc (creditBody scale.name) 5
  scale_ : Body scale.proc scaleCode 0

def Kernel.tuning (g : Kernel p q) : Tuning p :=
  ⟨g.h.leaf,g.h.credit,g.h.scale,g.leaf,g.credit,g.scale⟩

end ViveProofs.Libraries.IndexedSort
