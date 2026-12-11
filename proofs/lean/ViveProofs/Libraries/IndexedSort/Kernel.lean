-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Call

namespace ViveProofs.Libraries.IndexedSort

open Vive.Core Reference Library

abbrev Target (p : Checked) := Worker p (fun _ => Unit)

def target (p : Checked) (q : CheckedProc) (pc : Nat) : Option (Target p) :=
  Worker.find? p q pc fun _ => some ()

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
  let (cmp,reference) ← nestedTargets? direction 4 7
  let .step (.object (.read _ _ _ shape)) .. ← cmp.proc.code[2]? | none
  return (cmp,reference,shape)

def helpers? (p : Checked) (q : CheckedProc) : Option (Helpers p) := do
  let leaf ← target p q 4
  let insertion ← target p q 5
  let direction ← target p q 7
  let quick ← target p q 29
  let (partition,pivot) ← nestedTargets? quick 11 6
  let (heap,sift) ← nestedTargets? quick 27 7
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

/-- Both forms of indexed insertion keep the range, budget and locals
    after the comparison operands. Interchange may need fewer operands. -/
def insertionBody (cmpPrefix swapPrefix : List Nat) (cmp credit exchange : String) : List Instr :=
  let base := cmpPrefix.length
  let stop := base + 1
  let probing := base + 2
  let complete := base + 3
  let i := base + 4
  let moved := base + 5
  let j := base + 6
  let before := base + 7
  let order := base + 8
  let progress := base + 9
  let available := base + 10
  [.step (.set (base + 11) (.reg base)) 1 1,
   .step (.set (base + 12) (.reg stop)) 2 2,
   .step (.set (base + 13) (.reg probing)) 3 3,
   .step (.set i (.reg base)) 4 4,
   .step (.set moved (.lit 0)) 5 5,
   .step (.bin .add i (.reg i) (.lit 1)) 6 6,
   .step (.cmp .lt (.reg i) (.reg stop)) 7 24,
   .step (.set j (.reg i)) 8 8,
   .step (.cmp .lt (.reg base) (.reg j)) 9 5,
   .step (.bin .sub before (.reg j) (.lit 1)) 10 10,
   .step (.call cmp [] (cmpPrefix ++ [j,before,order]) []) 11 28,
   .step (.cmp .eq (.reg order) (.lit 0)) 12 22,
   .step (.drop order) 13 13,
   .step (.cmp .eq (.reg probing) (.lit 0)) 19 14,
   .step (.bin .sub progress (.reg i) (.reg base)) 15 15,
   .step (.clear available) 16 16,
   .step (.call credit [] [progress,available] []) 17 28,
   .step (.cmp .lt (.reg moved) (.reg available)) 18 26,
   .step (.bin .add moved (.reg moved) (.lit 1)) 19 19,
   .step (.call exchange [] (swapPrefix ++ [j,before]) []) 20 28,
   .step (.set j (.reg before)) 21 21,
   .jump 8,
   .step (.drop order) 23 23,
   .jump 5,
   .step (.set complete (.lit 1)) 25 25,
   .ret true,
   .step (.set complete (.lit 0)) 27 27,
   .ret true,
   .ret false]

def cmpCode (sh : ObjectShape) (callee : String) : List Instr :=
  [.step (.set 8 (.reg 1)) 1 1,
   .step (.set 9 (.reg 2)) 2 2,
   .step (.object (.read 4 0 (.reg 1) sh)) 3 9,
   .step (.object (.read 5 0 (.reg 2) sh)) 4 9,
   .step (.borrow 6 4 { indirect := false, fieldsRev := [] }) 5 5,
   .step (.borrow 7 5 { indirect := false, fieldsRev := [] }) 6 6,
   .step (.set 3 (.lit 1)) 7 7,
   .step (.call callee [] [6, 7, 3] []) 10 10,
   .ret true,
   .ret false,
   .step (.endLoans [6, 7]) 8 8]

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

def directionCode (h : Helpers p) : List Instr :=
  [.step (.set 6 (.reg 1)) 1 1,
   .step (.set 3 (.lit 1)) 2 2,
   .step (.cmp .lt (.reg 3) (.reg 1)) 3 22,
   .step (.bin .sub 4 (.reg 3) (.lit 1)) 4 4,
   .step (.call h.cmp.name [] [0, 4, 3, 5] []) 5 28,
   .step (.bin .add 3 (.reg 3) (.lit 1)) 6 6,
   .step (.cmp .eq (.reg 5) (.lit 1)) 7 9,
   .step (.drop 5) 8 8,
   .jump 2,
   .step (.cmp .eq (.reg 5) (.lit 0)) 10 16,
   .step (.drop 5) 11 11,
   .step (.cmp .lt (.reg 3) (.reg 1)) 12 22,
   .step (.bin .sub 4 (.reg 3) (.lit 1)) 13 13,
   .step (.call h.cmp.name [] [0, 4, 3, 5] []) 14 28,
   .step (.bin .add 3 (.reg 3) (.lit 1)) 15 15,
   .step (.cmp .eq (.reg 5) (.lit 2)) 26 10,
   .step (.drop 5) 17 17,
   .step (.cmp .lt (.reg 3) (.reg 1)) 18 24,
   .step (.bin .sub 4 (.reg 3) (.lit 1)) 19 19,
   .step (.call h.cmp.name [] [0, 4, 3, 5] []) 20 28,
   .step (.bin .add 3 (.reg 3) (.lit 1)) 21 21,
   .step (.cmp .eq (.reg 5) (.lit 0)) 26 16,
   .step (.set 2 (.lit 0)) 23 23,
   .ret true,
   .step (.set 2 (.lit 1)) 25 25,
   .ret true,
   .step (.set 2 (.lit 2)) 27 27,
   .ret true,
   .ret false]

def quickCode (h : Helpers p) : List Instr :=
  [.step (.set 16 (.lit 0)) 1 1,
   .step (.set 13 (.reg 1)) 2 2,
   .step (.set 14 (.reg 2)) 3 3,
   .step (.set 15 (.reg 3)) 4 4,
   .step (.set 7 (.reg 1)) 5 5,
   .step (.set 8 (.reg 2)) 6 6,
   .step (.set 9 (.reg 3)) 7 7,
   .step (.bin .sub 10 (.reg 8) (.reg 7)) 8 8,
   .step (.call h.leaf.name [] [10] []) 25 9,
   .step (.cmp .eq (.reg 9) (.lit 0)) 27 10,
   .step (.bin .sub 9 (.reg 9) (.lit 1)) 11 11,
   .step (.call h.partition.name [] [0, 7, 8, 4, 5] []) 12 29,
   .step (.bin .sub 11 (.reg 4) (.reg 7)) 13 13,
   .step (.bin .sub 12 (.reg 8) (.reg 5)) 14 14,
   .step (.cmp .lt (.reg 11) (.reg 12)) 15 19,
   .step (.cmp .lt (.lit 1) (.reg 11)) 16 17,
   .step (.call h.quick.name [] [0, 7, 4, 9] []) 17 29,
   .step (.set 7 (.reg 5)) 18 18,
   .jump 22,
   .step (.cmp .lt (.lit 1) (.reg 12)) 20 21,
   .step (.call h.quick.name [] [0, 5, 8, 9] []) 21 29,
   .step (.set 8 (.reg 4)) 22 22,
   .step (.drop 4) 23 23,
   .step (.drop 5) 24 24,
   .jump 7,
   .step (.call h.insertion.name [] [0, 7, 8, 16, 6] []) 26 29,
   .ret true,
   .step (.call h.heap.name [] [0, 7, 8] []) 28 29,
   .ret true,
   .ret false]

def partitionCode (h : Helpers p) : List Instr :=
  [.step (.set 15 (.reg 1)) 1 1,
   .step (.set 16 (.reg 2)) 2 2,
   .step (.bin .sub 6 (.reg 2) (.lit 1)) 3 3,
   .step (.bin .sub 8 (.reg 2) (.reg 1)) 4 4,
   .step (.bin .shr 9 (.reg 8) (.lit 1)) 5 5,
   .step (.bin .add 7 (.reg 1) (.reg 9)) 6 6,
   .step (.call h.pivot.name [] [0, 15, 7, 6, 5] []) 7 40,
   .step (.bin .sub 6 (.reg 2) (.lit 1)) 8 8,
   .step (.call h.swapAt.name [] [0, 5, 6] []) 9 40,
   .step (.set 10 (.reg 15)) 10 10,
   .step (.set 11 (.reg 15)) 11 11,
   .step (.cmp .lt (.reg 11) (.reg 6)) 12 35,
   .step (.call h.cmp.name [] [0, 11, 6, 12] []) 13 40,
   .step (.cmp .eq (.reg 12) (.lit 1)) 20 14,
   .step (.call h.swapAt.name [] [0, 10, 11] []) 15 40,
   .step (.select .eq 13 (.reg 12) (.lit 0) (.lit 1) (.lit 0)) 16 16,
   .step (.drop 12) 17 17,
   .step (.bin .add 10 (.reg 10) (.reg 13)) 18 18,
   .step (.bin .add 11 (.reg 11) (.lit 1)) 19 19,
   .jump 11,
   .step (.drop 12) 21 21,
   .step (.call h.swapAt.name [] [0, 10, 11] []) 22 40,
   .step (.bin .add 14 (.reg 10) (.lit 1)) 23 23,
   .step (.bin .add 11 (.reg 11) (.lit 1)) 24 24,
   .step (.cmp .lt (.reg 11) (.reg 6)) 25 36,
   .step (.call h.cmp.name [] [0, 11, 6, 12] []) 26 40,
   .step (.cmp .eq (.reg 12) (.lit 2)) 32 27,
   .step (.call h.swapAt.name [] [0, 14, 11] []) 28 40,
   .step (.cmp .eq (.reg 12) (.lit 1)) 31 29,
   .step (.call h.swapAt.name [] [0, 10, 14] []) 30 40,
   .step (.bin .add 10 (.reg 10) (.lit 1)) 31 31,
   .step (.bin .add 14 (.reg 14) (.lit 1)) 32 32,
   .step (.drop 12) 33 33,
   .step (.bin .add 11 (.reg 11) (.lit 1)) 34 34,
   .jump 24,
   .step (.set 14 (.reg 10)) 36 36,
   .step (.call h.swapAt.name [] [0, 14, 6] []) 37 40,
   .step (.set 3 (.reg 10)) 38 38,
   .step (.bin .add 4 (.reg 14) (.lit 1)) 39 39,
   .ret true,
   .ret false]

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

def heapCode (h : Helpers p) : List Instr :=
  [.step (.set 8 (.reg 1)) 1 1,
   .step (.set 9 (.reg 2)) 2 2,
   .step (.bin .sub 3 (.reg 2) (.reg 1)) 3 3,
   .step (.bin .shr 4 (.reg 3) (.lit 1)) 4 4,
   .step (.set 5 (.lit 0)) 5 5,
   .step (.cmp .eq (.reg 4) (.lit 0)) 9 6,
   .step (.bin .sub 4 (.reg 4) (.lit 1)) 7 7,
   .step (.call h.sift.name [] [0, 8, 4, 3] []) 8 17,
   .jump 5,
   .step (.set 6 (.reg 3)) 10 10,
   .step (.cmp .lt (.lit 1) (.reg 6)) 11 16,
   .step (.bin .sub 6 (.reg 6) (.lit 1)) 12 12,
   .step (.bin .add 7 (.reg 8) (.reg 6)) 13 13,
   .step (.call h.swapAt.name [] [0, 8, 7] []) 14 17,
   .step (.call h.sift.name [] [0, 8, 5, 6] []) 15 17,
   .jump 10,
   .ret true,
   .ret false]

def siftCode (h : Helpers p) : List Instr :=
  [.step (.set 12 (.reg 1)) 1 1,
   .step (.set 13 (.reg 2)) 2 2,
   .step (.set 14 (.reg 3)) 3 3,
   .step (.set 5 (.reg 2)) 4 4,
   .step (.bin .shr 6 (.reg 3) (.lit 1)) 5 5,
   .step (.cmp .lt (.reg 5) (.reg 6)) 6 24,
   .step (.bin .shl 7 (.reg 5) (.lit 1)) 7 7,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 8 8,
   .step (.bin .add 8 (.reg 7) (.lit 1)) 9 9,
   .step (.cmp .lt (.reg 8) (.reg 3)) 10 16,
   .step (.bin .add 9 (.reg 1) (.reg 7)) 11 11,
   .step (.bin .add 10 (.reg 1) (.reg 8)) 12 12,
   .step (.call h.cmp.name [] [0, 9, 10, 4] []) 13 25,
   .step (.cmp .eq (.reg 4) (.lit 0)) 14 15,
   .step (.set 7 (.reg 8)) 15 15,
   .step (.drop 4) 16 16,
   .step (.bin .add 11 (.reg 1) (.reg 5)) 17 17,
   .step (.bin .add 9 (.reg 1) (.reg 7)) 18 18,
   .step (.call h.cmp.name [] [0, 11, 9, 4] []) 19 25,
   .step (.cmp .eq (.reg 4) (.lit 0)) 20 24,
   .step (.drop 4) 21 21,
   .step (.call h.swapAt.name [] [0, 11, 9] []) 22 25,
   .step (.set 5 (.reg 7)) 23 23,
   .jump 5,
   .ret true,
   .ret false]

/-- The control workers of the adaptive sort and their exact resolved calls.
    Element comparison and interchange are specified separately. -/
structure Kernel (p : Checked) (q : CheckedProc) where
  h : Helpers p
  sort : Body q (sortCode h) 14
  leaf : Body h.leaf.proc (leafCode h) 3
  scale : Body h.scale.proc scaleCode 0
  insertion : Body h.insertion.proc (insertionCode h) 13
  credit : Body h.credit.proc (creditCode h) 5
  direction : Body h.direction.proc (directionCode h) 4
  quick : Body h.quick.proc (quickCode h) 13
  partition : Body h.partition.proc (partitionCode h) 12
  pivot : Body h.pivot.proc (pivotCode h) 6
  heap : Body h.heap.proc (heapCode h) 7
  sift : Body h.sift.proc (siftCode h) 11

private def quickBodies? [DecidableEq Instr] (h : Helpers p) := do
  let quick ← body? h.quick.proc (quickCode h) 13
  let partition ← body? h.partition.proc (partitionCode h) 12
  let pivot ← body? h.pivot.proc (pivotCode h) 6
  let heap ← body? h.heap.proc (heapCode h) 7
  let sift ← body? h.sift.proc (siftCode h) 11
  return (quick,partition,pivot,heap,sift)

def kernel? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Kernel p q) := do
  let h ← helpers? p q
  let sort ← body? q (sortCode h) 14
  let leaf ← body? h.leaf.proc (leafCode h) 3
  let scale ← body? h.scale.proc scaleCode 0
  let insertion ← body? h.insertion.proc (insertionCode h) 13
  let credit ← body? h.credit.proc (creditCode h) 5
  let direction ← body? h.direction.proc (directionCode h) 4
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
