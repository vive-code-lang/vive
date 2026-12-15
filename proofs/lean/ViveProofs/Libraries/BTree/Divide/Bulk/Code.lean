-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Chain.Worker
import ViveProofs.Libraries.BTree.Divide.Bulk.Stock
import ViveProofs.Libraries.BTree.Divide.Bulk.Saved
import ViveProofs.Libraries.BTree.Repack.Worker

namespace ViveProofs.Libraries.BTree.Divide.Bulk

open Vive.Core Reference Library IndexedSort Traversal

def code (spine chain repack : String) : List Instr :=
  [.step (.unpack 0 [40, 41, 42, 43, 44, 45, 46, 47]) 1 1,
   .step (.unpack 1 [32, 33, 34, 35, 36, 37, 38, 39]) 2 2,
   .step (.set 48 (.lit 0)) 3 3,
   .step (.bin .sub 5 (.reg 4) (.reg 2)) 4 4,
   .step (.select .eq 6 (.reg 3) (.lit 0) (.reg 2) (.reg 5)) 5 5,
   .step (.set 7 (.lit 0)) 6 6,
   .step (.borrow 8 40 ⟨false,[]⟩) 7 7,
   .step (.call spine [] [8, 32, 7, 43, 48] []) 62 63,
   .step (.borrow 9 40 ⟨false,[]⟩) 9 9,
   .step (.call chain [] [9, 32, 7, 42, 6, 10] []) 64 65,
   .step (.borrow 11 40 ⟨false,[]⟩) 11 11,
   .step (.bin .sub 12 (.reg 4) (.reg 6)) 12 12,
   .step (.call chain [] [11, 32, 7, 42, 12, 13] []) 66 67,
   .step (.cmp .eq (.reg 3) (.lit 0)) 17 14,
   .step (.set 14 (.reg 10)) 15 15,
   .step (.set 10 (.reg 13)) 16 16,
   .step (.set 13 (.reg 14)) 17 17,
   .step (.scalar 15 (.boolSet true)) 18 18,
   .step (.call repack [] [32, 34, 2, 2, 15, 35, 36] []) 19 59,
   .step (.set 16 (.reg 2)) 20 20,
   .step (.cmp .eq (.reg 16) (.lit 0)) 30 21,
   .step (.bin .sub 22 (.reg 16) (.lit 1)) 22 22,
   .step (.bin .sub 23 (.reg 10) (.lit 1)) 23 23,
   .step (.borrow 24 42 ⟨false,[]⟩) 24 24,
   .step (.load 10 24 (.reg 23)) 25 68,
   .step (.drop 24) 26 26,
   .step (.store 34 (.reg 22) (.reg 23)) 27 49,
   .step (.smove 41 (.reg 23) 33 (.reg 22)) 28 49,
   .step (.set 16 (.reg 22)) 29 29,
   .jump 20,
   .step (.scalar 25 (.boolSet false)) 31 31,
   .step (.call repack [] [40, 42, 13, 5, 25, 43, 44] []) 32 30,
   .step (.set 45 (.lit 0)) 33 33,
   .step (.set 26 (.reg 2)) 34 34,
   .step (.set 28 (.lit 0)) 35 35,
   .step (.cmp .lt (.reg 28) (.reg 2)) 36 45,
   .step (.set 27 (.reg 28)) 37 37,
   .step (.borrow 30 34 ⟨false,[]⟩) 38 38,
   .step (.load 29 30 (.reg 28)) 39 69,
   .step (.drop 30) 40 40,
   .step (.set 31 (.reg 47)) 41 41,
   .step (.store 42 (.reg 29) (.reg 47)) 42 37,
   .step (.bin .add 47 (.reg 29) (.lit 1)) 43 43,
   .step (.bin .add 28 (.reg 28) (.lit 1)) 44 44,
   .jump 35,
   .step (.set 38 (.reg 2)) 46 46,
   .step (.pack 0 [40, 41, 42, 43, 44, 45, 46, 47]) 47 47,
   .step (.pack 1 [32, 33, 34, 35, 36, 37, 38, 39]) 48 48,
   .ret true,
   .step (.set 17 (.reg 2)) 50 50,
   .step (.set 19 (.reg 16)) 51 51,
   .step (.cmp .lt (.reg 19) (.reg 2)) 52 59,
   .step (.set 18 (.reg 19)) 53 53,
   .step (.borrow 21 34 ⟨false,[]⟩) 54 54,
   .step (.load 20 21 (.reg 19)) 55 70,
   .step (.drop 21) 56 56,
   .step (.smove 33 (.reg 19) 41 (.reg 20)) 57 53,
   .step (.bin .add 19 (.reg 19) (.lit 1)) 58 58,
   .jump 51,
   .step (.pack 0 [40, 41, 42, 43, 44, 45, 46, 47]) 60 60,
   .step (.pack 1 [32, 33, 34, 35, 36, 37, 38, 39]) 61 61,
   .ret false,
   .step (.endLoans [8]) 8 8,
   .step (.endLoans [8]) 59 59,
   .step (.endLoans [9]) 10 10,
   .step (.endLoans [9]) 59 59,
   .step (.endLoans [11]) 13 13,
   .step (.endLoans [11]) 59 59,
   .step (.endLoans [24]) 49 49,
   .step (.endLoans [30]) 37 37,
   .step (.endLoans [21]) 53 53]

structure Layout (p : Checked) (q : CheckedProc) where
  spine : Target p
  chain : Target p
  repack : Target p
  walk : Spine.Layout p spine.proc
  order : Chain.Layout p chain.proc
  build : Repack.Layout repack.proc
  body : Body q (code spine.name chain.name repack.name) 44

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 7
  let b ← target p q 9
  let c ← target p q 18
  return ⟨a,b,c,←Spine.inspect p a.proc,←Chain.inspect p b.proc,←Repack.inspect c.proc,
    (←body? q (code a.name b.name c.name) 44).down⟩

variable {v : Arena}

def args (x : Entry.Needle v) (u dst : Arena) :=
  #[some u.object,some dst.object,reg (moving x).n,reg (high x).toNat,reg v.n]

def post (x : Entry.Needle v) (small : Arena) (m : Memory) : Post := fun ok ys after =>
  ∃ u dst, ok=true ∧ ys=args x u dst ∧ after=m ∧ Pieces x small u dst

end ViveProofs.Libraries.BTree.Divide.Bulk
