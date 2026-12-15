-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Map.Model
import ViveProofs.Libraries.BTree.Insert.Worker
import ViveProofs.Libraries.BTree.Insert.Leaf.Worker

namespace ViveProofs.Libraries.BTree.Insert.Map

open Vive.Core Reference Library IndexedSort

def strictCode (site add : String) : List Instr :=
  [.step (.borrow 3 1 ⟨false,[]⟩) 1 1,
   .step (.call site [] [0, 3, 4] []) 9 10,
   .step (.caseOf 4 0 [5, 6] false) 4 3,
   .step (.caseOf 4 1 [7] false) 6 3,
   .step (.call add [] [0, 5, 6, 1, 2] []) 5 7,
   .jump 8,
   .step (.drop 7) 7 7,
   .ret false,
   .ret true,
   .step (.endLoans [3]) 2 2,
   .step (.endLoans [3]) 7 7]

def absentCode (site add : String) : List Instr :=
  [.step (.borrow 4 1 ⟨false,[]⟩) 1 1,
   .step (.call site [] [0, 4, 5] []) 13 14,
   .step (.caseOf 5 0 [6, 7] false) 4 3,
   .step (.caseOf 5 1 [8] false) 7 3,
   .step (.call add [] [0, 6, 7, 1, 2] []) 5 12,
   .step (.set 3 (.lit 1)) 6 6,
   .ret true,
   .step (.drop 8) 8 8,
   .step (.drop 2) 9 9,
   .step (.drop 1) 10 10,
   .step (.set 3 (.lit 0)) 11 11,
   .ret true,
   .ret false,
   .step (.endLoans [4]) 2 2,
   .step (.endLoans [4]) 12 12]

def putCode (site add : String) : List Instr :=
  [.step (.unpack 0 [8, 9, 10, 11, 12, 13, 14, 15]) 1 1,
   .step (.borrow 3 1 ⟨false,[]⟩) 2 2,
   .step (.pack 0 [8, 9, 10, 11, 12, 13, 14, 15]) 3 3,
   .step (.call site [] [0, 3, 4] []) 21 22,
   .step (.unpack 0 [8, 9, 10, 11, 12, 13, 14, 15]) 6 6,
   .step (.unpack 0 [8, 9, 10, 11, 12, 13, 14, 15]) 19 19,
   .step (.caseOf 4 0 [5, 6] false) 8 7,
   .step (.caseOf 4 1 [7] false) 13 7,
   .step (.pack 0 [8, 9, 10, 11, 12, 13, 14, 15]) 9 9,
   .step (.call add [] [0, 5, 6, 1, 2] []) 10 11,
   .step (.unpack 0 [8, 9, 10, 11, 12, 13, 14, 15]) 12 12,
   .step (.unpack 0 [8, 9, 10, 11, 12, 13, 14, 15]) 19 19,
   .jump 17,
   .step (.exchangeField 9 (.reg 7) 1 2) 14 19,
   .step (.drop 2) 15 15,
   .step (.drop 1) 16 16,
   .jump 17,
   .step (.pack 0 [8, 9, 10, 11, 12, 13, 14, 15]) 18 18,
   .ret true,
   .step (.pack 0 [8, 9, 10, 11, 12, 13, 14, 15]) 20 20,
   .ret false,
   .step (.endLoans [3]) 4 4,
   .step (.endLoans [3]) 5 5]

def Mode.code : Mode → String → String → List Instr
  | .strict => strictCode
  | .absent => absentCode
  | .put => putCode

def Mode.locals : Mode → Nat | .put => 13 | _ => 5

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (op : Mode) where
  site : Target p
  add : Target p
  body : Body q (op.code site.name add.name) op.locals
  search : Insert.Layout p site.proc key
  leaf : Leaf.Layout p add.proc

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) (op : Mode) : Option (Layout p q key op) := do
  let a ← target p q (if op=.put then 3 else 1)
  let b ← target p q (if op=.put then 9 else 4)
  let body ← body? q (op.code a.name b.name) op.locals
  Layout.mk a b body.down <$> Insert.inspect p a.proc key <*> Leaf.inspect p b.proc

def start (x : Entry.Needle v) (val : Value) :=
  ((Bank.empty.set 0 (some v.object)).set 1 (some x.needle)).set 2 (some val)

def search (u : Arena) (j : Nat) (hit : Option Place) (s : Bank) :=
  (s.set 0 (some u.object)).set j (hit.map Place.value)

def add (u : Arena) (s : Bank) := ((s.set 0 (some u.object)).set 1 none).set 2 none

end ViveProofs.Libraries.BTree.Insert.Map
