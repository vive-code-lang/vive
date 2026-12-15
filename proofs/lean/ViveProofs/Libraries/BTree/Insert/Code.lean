-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Grow.Code
import ViveProofs.Libraries.BTree.Pages.Split.Correct
import ViveProofs.Libraries.BTree.Pages.Search
import ViveProofs.Libraries.BTree.Entry.Find.Worker

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort

structure Links (p : Checked) where
  seek : Target p
  grow : Target p
  page : Target p
  split : Target p
  scan : Target p
  pick : Target p

def code (links : Links p) : List Instr :=
  [.step (.set 41 (.lit 0)) 1 1,
   .step (.unpack 0 [3, 4, 5, 6, 7, 8, 9, 10]) 2 2,
   .step (.scap 11 4) 3 3,
   .step (.slen 12 4) 4 4,
   .step (.cmp .eq (.reg 12) (.reg 11)) 5 16,
   .step (.borrow 39 3 ⟨false,[]⟩) 6 6,
   .step (.borrow 40 4 ⟨false,[]⟩) 7 7,
   .step (.call links.seek.name [] [39, 40, 1, 6, 13, 14, 15] []) 66 67,
   .step (.set 16 (.reg 15)) 9 9,
   .step (.inject 2 1 [16]) 10 10,
   .step (.pack 0 [3, 4, 5, 6, 7, 8, 9, 10]) 11 11,
   .ret true,
   .step (.call links.grow.name [] [3, 5, 4, 11] []) 13 64,
   .step (.cmp .eq (.reg 6) (.lit 0)) 14 16,
   .step (.set 6 (.lit 20)) 15 15,
   .step (.set 7 (.lit 40)) 16 16,
   .step (.load 17 3 (.reg 6)) 17 64,
   .step (.cmp .eq (.reg 17) (.lit 9)) 18 23,
   .step (.call links.page.name [] [3, 7, 8, 18] []) 19 64,
   .step (.bin .add 19 (.reg 18) (.lit 10)) 20 20,
   .step (.store 3 (.reg 19) (.reg 6)) 21 64,
   .step (.call links.split.name [] [3, 7, 8, 18, 41, 6] []) 22 64,
   .step (.set 6 (.reg 18)) 23 23,
   .step (.set 20 (.reg 6)) 24 24,
   .step (.set 21 (.lit 1)) 25 25,
   .step (.clear 22) 26 26,
   .step (.borrow 42 3 ⟨false,[]⟩) 27 27,
   .step (.borrow 43 4 ⟨false,[]⟩) 28 28,
   .step (.call links.scan.name [] [42, 43, 1, 20, 21, 22] []) 68 69,
   .step (.set 23 (.reg 22)) 30 30,
   .step (.inject 2 1 [23]) 31 31,
   .step (.pack 0 [3, 4, 5, 6, 7, 8, 9, 10]) 32 32,
   .ret true,
   .step (.bin .add 25 (.reg 20) (.lit 10)) 34 34,
   .step (.load 24 3 (.reg 25)) 35 64,
   .step (.cmp .eq (.reg 24) (.lit 0)) 36 41,
   .step (.set 26 (.reg 20)) 37 37,
   .step (.set 27 (.reg 21)) 38 38,
   .step (.inject 2 0 [26, 27]) 39 39,
   .step (.pack 0 [3, 4, 5, 6, 7, 8, 9, 10]) 40 40,
   .ret true,
   .step (.bin .add 29 (.reg 20) (.lit 10)) 42 42,
   .step (.bin .add 30 (.reg 29) (.reg 21)) 43 43,
   .step (.load 28 3 (.reg 30)) 44 64,
   .step (.load 31 3 (.reg 28)) 45 64,
   .step (.cmp .eq (.reg 31) (.lit 9)) 46 62,
   .step (.call links.split.name [] [3, 7, 8, 20, 21, 28] []) 47 64,
   .step (.bin .add 33 (.reg 20) (.lit 1)) 48 48,
   .step (.bin .add 34 (.reg 33) (.reg 21)) 49 49,
   .step (.load 32 3 (.reg 34)) 50 64,
   .step (.clear 35) 51 51,
   .step (.borrow 44 4 ⟨false,[]⟩) 52 52,
   .step (.call links.pick.name [] [44, 1, 32, 35] []) 70 71,
   .step (.cmp .eq (.reg 35) (.lit 1)) 54 58,
   .step (.set 36 (.reg 32)) 55 55,
   .step (.inject 2 1 [36]) 56 56,
   .step (.pack 0 [3, 4, 5, 6, 7, 8, 9, 10]) 57 57,
   .ret true,
   .step (.cmp .eq (.reg 35) (.lit 0)) 59 62,
   .step (.bin .add 37 (.reg 20) (.lit 11)) 60 60,
   .step (.bin .add 38 (.reg 37) (.reg 21)) 61 61,
   .step (.load 28 3 (.reg 38)) 62 64,
   .step (.set 20 (.reg 28)) 63 63,
   .jump 25,
   .step (.pack 0 [3, 4, 5, 6, 7, 8, 9, 10]) 65 65,
   .ret false,
   .step (.endLoans [39, 40]) 8 8,
   .step (.endLoans [39, 40]) 12 12,
   .step (.endLoans [42, 43]) 29 29,
   .step (.endLoans [42, 43]) 33 33,
   .step (.endLoans [44]) 53 53,
   .step (.endLoans [44]) 64 64]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  links : Links p
  body : Body q (code links) 42
  seek : Entry.Find.Layout p links.seek.proc key
  grow : Grow.Layout p links.grow.proc
  page : Pages.New.Layout links.page.proc
  split : Pages.Split.Layout p links.split.proc
  scan : Entry.Scan.Layout p links.scan.proc key
  pick : Entry.RankKey.Layout p links.pick.proc key

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let s ← Links.mk <$> target p q 7 <*> target p q 12 <*> target p q 18 <*> target p q 21 <*>
    target p q 28 <*> target p q 52
  let body ← body? q (code s) 42
  Layout.mk s body.down <$> Entry.Find.inspect p s.seek.proc key <*> Grow.inspect p s.grow.proc <*>
    Pages.New.inspect s.page.proc <*> Pages.Split.inspect p s.split.proc <*> Entry.Scan.inspect p s.scan.proc key <*>
    Entry.RankKey.inspect p s.pick.proc key

end ViveProofs.Libraries.BTree.Insert
