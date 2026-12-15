-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Put
import ViveProofs.Libraries.BTree.Append.Take
import ViveProofs.Libraries.BTree.Into.Open
import ViveProofs.Libraries.BTree.Into.Empty
import ViveProofs.Libraries.BTree.Into.Reuse.Worker
import ViveProofs.Libraries.BTree.Length.Reader
import ViveProofs.Libraries.BTree.Repack.Worker
import ViveProofs.Libraries.BTree.Vacancy.Init
import ViveProofs.Libraries.StructuralKeys.Reader.Relations

namespace ViveProofs.Libraries.BTree.Append

open Vive.Core Reference Library IndexedSort Traversal

structure Targets (p : Checked) where
  length : Target p
  init : Target p
  open_ : Target p
  spine : Target p
  take : Target p
  rank : Target p
  put : Target p
  free : Target p
  reuse : Target p
  repack : Target p

def code (d : Targets p) : List Instr :=
  [.step (.set 37 (.lit 0)) 1 1,
   .step (.borrow 2 1 ⟨false,[]⟩) 2 2,
   .step (.call d.length.name [] [2,3] []) 90 90,
   .step (.cmp .eq (.reg 3) (.lit 0)) 4 5,
   .ret true,
   .step (.borrow 4 0 ⟨false,[]⟩) 6 6,
   .step (.call d.length.name [] [4,5] []) 91 91,
   .step (.cmp .eq (.reg 5) (.lit 0)) 8 13,
   .step (.move 1 6) 9 9,
   .step (.move 0 7) 10 10,
   .step (.move 6 0) 11 11,
   .step (.move 7 1) 12 12,
   .ret true,
   .step (.bin .add 8 (.reg 5) (.reg 3)) 14 14,
   .step (.cmp .le (.reg 5) (.reg 8)) 15 89,
   .step (.call d.init.name [] [9,8] []) 16 89,
   .step (.call d.open_.name [] [0,10] []) 17 17,
   .step (.unpack 10 [30,31,32,33,34,35,36]) 18 18,
   .step (.call d.open_.name [] [1,11] []) 19 19,
   .step (.unpack 11 [38,39,40,41,42,43,44]) 20 20,
   .step (.unpack 9 [12,13,14,15,16,17,18,19]) 21 21,
   .step (.borrow 20 30 ⟨false,[]⟩) 22 22,
   .step (.set 21 (.reg 33)) 23 23,
   .step (.call d.spine.name [] [20,32,35,21,37] []) 92 93,
   .jump 21,
   .step (.borrow 22 38 ⟨false,[]⟩) 26 26,
   .step (.set 23 (.reg 41)) 27 27,
   .step (.call d.spine.name [] [22,40,43,23,37] []) 94 95,
   .jump 25,
   .step (.pack 10 [30,31,32,33,34,35,36]) 30 30,
   .step (.call d.take.name [] [10,24] []) 31 32,
   .step (.unpack 10 [30,31,32,33,34,35,36]) 33 33,
   .step (.unpack 10 [30,31,32,33,34,35,36]) 62 62,
   .step (.pack 11 [38,39,40,41,42,43,44]) 34 34,
   .step (.call d.take.name [] [11,25] []) 35 36,
   .step (.unpack 11 [38,39,40,41,42,43,44]) 38 38,
   .step (.unpack 11 [38,39,40,41,42,43,44]) 37 37,
   .jump 73,
   .step (.borrow 26 24 ⟨false,[0]⟩) 39 39,
   .step (.borrow 27 25 ⟨false,[0]⟩) 40 40,
   .step (.set 28 (.lit 1)) 41 41,
   .step (.call d.rank.name [] [26,27,28] []) 96 96,
   .step (.cmp .eq (.reg 28) (.lit 2)) 43 50,
   .step (.call d.put.name [] [13,25] []) 44 44,
   .step (.pack 11 [38,39,40,41,42,43,44]) 45 45,
   .step (.call d.take.name [] [11,25] []) 46 47,
   .step (.unpack 11 [38,39,40,41,42,43,44]) 48 48,
   .step (.unpack 11 [38,39,40,41,42,43,44]) 49 49,
   .jump 38,
   .jump 73,
   .step (.cmp .eq (.reg 28) (.lit 0)) 51 58,
   .step (.call d.put.name [] [13,24] []) 52 52,
   .step (.pack 10 [30,31,32,33,34,35,36]) 53 53,
   .step (.call d.take.name [] [10,24] []) 54 55,
   .step (.unpack 10 [30,31,32,33,34,35,36]) 56 56,
   .step (.unpack 10 [30,31,32,33,34,35,36]) 57 57,
   .jump 38,
   .jump 67,
   .step (.drop 24) 59 59,
   .step (.call d.put.name [] [13,25] []) 60 60,
   .jump 61,
   .jump 29,
   .jump 63,
   .step (.pack 11 [38,39,40,41,42,43,44]) 64 64,
   .step (.call d.take.name [] [11,25] []) 65 66,
   .step (.unpack 11 [38,39,40,41,42,43,44]) 67 67,
   .step (.unpack 11 [38,39,40,41,42,43,44]) 75 75,
   .step (.call d.put.name [] [13,25] []) 68 68,
   .jump 63,
   .step (.pack 10 [30,31,32,33,34,35,36]) 70 70,
   .step (.call d.take.name [] [10,24] []) 71 72,
   .step (.unpack 10 [30,31,32,33,34,35,36]) 73 73,
   .step (.unpack 10 [30,31,32,33,34,35,36]) 75 75,
   .step (.call d.put.name [] [13,24] []) 74 74,
   .jump 69,
   .step (.pack 10 [30,31,32,33,34,35,36]) 76 76,
   .step (.call d.free.name [] [10] []) 79 77,
   .step (.unpack 10 [30,31,32,33,34,35,36]) 78 78,
   .jump 75,
   .step (.pack 11 [38,39,40,41,42,43,44]) 80 80,
   .step (.call d.reuse.name [] [11,1] []) 83 81,
   .step (.unpack 11 [38,39,40,41,42,43,44]) 82 82,
   .jump 79,
   .step (.slen 18 13) 84 84,
   .step (.scalar 29 (.boolSet true)) 85 85,
   .step (.call d.repack.name [] [12,14,18,18,29,15,16] []) 87 86,
   .jump 84,
   .step (.pack 0 [12,13,14,15,16,17,18,19]) 88 88,
   .ret true,
   .ret false,
   .step (.endLoans [2]) 3 3,
   .step (.endLoans [4]) 7 7,
   .step (.endLoans [20]) 25 25,
   .step (.endLoans [20]) 24 24,
   .step (.endLoans [22]) 29 29,
   .step (.endLoans [22]) 28 28,
   .step (.endLoans [26,27]) 42 42]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) extends Targets p where
  body : Body q (code toTargets) 43
  count : Body length.proc Length.code 1
  allocate : Vacancy.Init.Layout p init.proc
  iterate : Into.Open.Layout open_.proc
  prepare : Spine.Layout p spine.proc
  read : Take.Layout p take.proc
  compare : StructuralKeys.Related .order p rank.proc key
  write : Put.Layout put.proc
  empty : Body free.proc Into.Empty.code 7
  recycle : Body reuse.proc Into.Reuse.code 12
  build : Repack.Layout repack.proc

private def targets? (p : Checked) (q : CheckedProc) : Option (Targets p) :=
  Targets.mk <$> target p q 2 <*> target p q 15 <*> target p q 16 <*> target p q 23 <*> target p q 30 <*>
    target p q 41 <*> target p q 43 <*> target p q 76 <*> target p q 80 <*> target p q 85

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let d ← targets? p q
  let body ← body? q (code d) 43
  (fun len init create spine take rank put free reuse build =>
    Layout.mk d body.down (PLift.down len) init (PLift.down create) spine take (PLift.down rank) put
      (PLift.down free) (PLift.down reuse) build) <$>
    body? d.length.proc Length.code 1 <*> Vacancy.Init.inspect p d.init.proc <*> Into.Open.inspect d.open_.proc <*>
    Spine.inspect p d.spine.proc <*> Take.inspect p d.take.proc <*> StructuralKeys.relate p d.rank.proc .order key <*>
    Put.inspect d.put.proc <*> body? d.free.proc Into.Empty.code 7 <*> body? d.reuse.proc Into.Reuse.code 12 <*>
    Repack.inspect d.repack.proc

abbrev Runs (p : Checked) (pol : RunPolicy) (q : CheckedProc) (m : Memory) (P : Post) (pc : Nat) (b : Bank → Bank) :=
  ∀ s, At p pol q 45 pc m (b s) P

end ViveProofs.Libraries.BTree.Append
