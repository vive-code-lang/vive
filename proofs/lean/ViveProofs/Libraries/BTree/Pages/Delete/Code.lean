-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Delete.Model
import ViveProofs.Libraries.BTree.Pages.Extreme.Worker

namespace ViveProofs.Libraries.BTree.Pages.Delete

open Vive.Core Reference Library IndexedSort

structure Targets (p : Checked) where
  scan : Target p
  prepare : Target p
  erase : Target p
  extreme : Target p
  merge : Target p

def code (t : Targets p) : List Instr :=
  [.step (.set 29 (.lit 1)) 1 1,
   .step (.set 30 (.lit 0)) 2 2,
   .step (.set 6 (.reg 3)) 3 3,
   .step (.set 7 (.lit 1)) 4 4,
   .step (.clear 8) 5 5,
   .step (.borrow 28 0 ⟨false,[]⟩) 6 6,
   .step (.call t.scan.name [] [28, 1, 2, 6, 7, 8] []) 48 49,
   .step (.bin .add 10 (.reg 6) (.lit 10)) 8 8,
   .step (.load 9 0 (.reg 10)) 9 10,
   .step (.cmp .eq (.reg 9) (.lit 0)) 10 11,
   .ret false,
   .step (.clear 11) 12 12,
   .step (.call t.prepare.name [] [0, 6, 7, 4, 11] []) 13 10,
   .step (.set 6 (.reg 11)) 14 14,
   .jump 4,
   .step (.bin .add 13 (.reg 6) (.lit 10)) 16 16,
   .step (.load 12 0 (.reg 13)) 17 10,
   .step (.cmp .eq (.reg 12) (.lit 0)) 18 22,
   .step (.clear 14) 19 19,
   .step (.call t.erase.name [] [0, 6, 7, 14] []) 20 10,
   .step (.set 5 (.reg 14)) 21 21,
   .ret true,
   .step (.bin .add 16 (.reg 6) (.lit 10)) 23 23,
   .step (.bin .add 15 (.reg 16) (.reg 7)) 24 24,
   .step (.load 17 0 (.reg 15)) 25 10,
   .step (.bin .add 19 (.reg 15) (.lit 1)) 26 26,
   .step (.load 18 0 (.reg 19)) 27 10,
   .step (.load 20 0 (.reg 17)) 28 10,
   .step (.cmp .lt (.lit 4) (.reg 20)) 29 36,
   .step (.bin .add 21 (.reg 6) (.lit 1)) 30 30,
   .step (.bin .add 22 (.reg 21) (.reg 7)) 31 31,
   .step (.clear 23) 32 32,
   .step (.call t.extreme.name [] [0, 17, 29, 4, 23] []) 33 10,
   .step (.store 0 (.reg 22) (.reg 23)) 34 10,
   .step (.set 5 (.reg 8)) 35 35,
   .ret true,
   .step (.load 24 0 (.reg 18)) 37 10,
   .step (.cmp .lt (.lit 4) (.reg 24)) 38 45,
   .step (.bin .add 25 (.reg 6) (.lit 1)) 39 39,
   .step (.bin .add 26 (.reg 25) (.reg 7)) 40 40,
   .step (.clear 27) 41 41,
   .step (.call t.extreme.name [] [0, 18, 30, 4, 27] []) 42 10,
   .step (.store 0 (.reg 26) (.reg 27)) 43 10,
   .step (.set 5 (.reg 8)) 44 44,
   .ret true,
   .step (.call t.merge.name [] [0, 6, 7, 17, 18, 4] []) 46 10,
   .step (.set 6 (.reg 17)) 47 47,
   .jump 4,
   .step (.endLoans [28]) 15 15,
   .step (.endLoans [28]) 7 7]

structure Layout (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) where
  links : Targets p
  body : Body q (code links) 25
  scan : Entry.Scan.Layout p links.scan.proc k
  prepare : Prepare.Layout p links.prepare.proc
  erase : Leaf.Layout p links.erase.proc
  extreme : Extreme.Layout p links.extreme.proc
  merge : Merge.Layout p links.merge.proc

def inspect (p : Checked) (q : CheckedProc) (k : StructuralKeys.Plan) : Option (Layout p q k) := do
  let t ← Targets.mk <$> target p q 6 <*> target p q 12 <*> target p q 19 <*> target p q 32 <*> target p q 45
  let body ← body? q (code t) 25
  Layout.mk t body.down <$> Entry.Scan.inspect p t.scan.proc k <*> Prepare.inspect p t.prepare.proc <*>
    Leaf.inspect p t.erase.proc <*> Extreme.inspect p t.extreme.proc <*> Merge.inspect p t.merge.proc

end ViveProofs.Libraries.BTree.Pages.Delete
