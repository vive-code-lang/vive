-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Chain.Worker
import ViveProofs.Libraries.BTree.Divide.Bulk.Stock
import ViveProofs.Libraries.BTree.Divide.Bulk.Saved
import ViveProofs.Libraries.BTree.Repack.Worker

namespace ViveProofs.Libraries.BTree.Divide.Bulk

open Vive.Core Reference Library IndexedSort Traversal

def code (spine chain repack : String) : List Instr :=
  [.step (.unpack 0 [42, 43, 44, 45, 46, 47, 48, 49]) 1 1,
   .step (.unpack 1 [33, 34, 35, 36, 37, 38, 39, 40]) 2 2,
   .step (.set 41 (.lit 0)) 3 3,
   .step (.bin .sub 5 (.reg 4) (.reg 2)) 4 4,
   .step (.select .eq 6 (.reg 3) (.lit 0) (.reg 2) (.reg 5)) 5 5,
   .step (.set 7 (.lit 0)) 6 6,
   .step (.borrow 8 42 ⟨false,[]⟩) 7 7,
   .step (.set 9 (.reg 45)) 8 8,
   .step (.call spine [] [8, 33, 7, 9, 41] []) 63 64,
   .step (.borrow 10 42 ⟨false,[]⟩) 10 10,
   .step (.call chain [] [10, 33, 7, 44, 6, 11] []) 65 66,
   .step (.borrow 12 42 ⟨false,[]⟩) 12 12,
   .step (.bin .sub 13 (.reg 4) (.reg 6)) 13 13,
   .step (.call chain [] [12, 33, 7, 44, 13, 14] []) 67 68,
   .step (.cmp .eq (.reg 3) (.lit 0)) 18 15,
   .step (.set 15 (.reg 11)) 16 16,
   .step (.set 11 (.reg 14)) 17 17,
   .step (.set 14 (.reg 15)) 18 18,
   .step (.scalar 16 (.boolSet true)) 19 19,
   .step (.call repack [] [33, 35, 2, 2, 16, 36, 37] []) 20 60,
   .step (.set 17 (.reg 2)) 21 21,
   .step (.cmp .eq (.reg 17) (.lit 0)) 31 22,
   .step (.bin .sub 23 (.reg 17) (.lit 1)) 23 23,
   .step (.bin .sub 24 (.reg 11) (.lit 1)) 24 24,
   .step (.borrow 25 44 ⟨false,[]⟩) 25 25,
   .step (.load 11 25 (.reg 24)) 26 69,
   .step (.drop 25) 27 27,
   .step (.store 35 (.reg 23) (.reg 24)) 28 50,
   .step (.smove 43 (.reg 24) 34 (.reg 23)) 29 50,
   .step (.set 17 (.reg 23)) 30 30,
   .jump 21,
   .step (.scalar 26 (.boolSet false)) 32 32,
   .step (.call repack [] [42, 44, 14, 5, 26, 45, 46] []) 33 31,
   .step (.set 47 (.lit 0)) 34 34,
   .step (.set 27 (.reg 2)) 35 35,
   .step (.set 29 (.lit 0)) 36 36,
   .step (.cmp .lt (.reg 29) (.reg 2)) 37 46,
   .step (.set 28 (.reg 29)) 38 38,
   .step (.borrow 31 35 ⟨false,[]⟩) 39 39,
   .step (.load 30 31 (.reg 29)) 40 70,
   .step (.drop 31) 41 41,
   .step (.set 32 (.reg 49)) 42 42,
   .step (.store 44 (.reg 30) (.reg 49)) 43 38,
   .step (.bin .add 49 (.reg 30) (.lit 1)) 44 44,
   .step (.bin .add 29 (.reg 29) (.lit 1)) 45 45,
   .jump 36,
   .step (.set 39 (.reg 2)) 47 47,
   .step (.pack 0 [42, 43, 44, 45, 46, 47, 48, 49]) 48 48,
   .step (.pack 1 [33, 34, 35, 36, 37, 38, 39, 40]) 49 49,
   .ret true,
   .step (.set 18 (.reg 2)) 51 51,
   .step (.set 20 (.reg 17)) 52 52,
   .step (.cmp .lt (.reg 20) (.reg 2)) 53 60,
   .step (.set 19 (.reg 20)) 54 54,
   .step (.borrow 22 35 ⟨false,[]⟩) 55 55,
   .step (.load 21 22 (.reg 20)) 56 71,
   .step (.drop 22) 57 57,
   .step (.smove 34 (.reg 20) 43 (.reg 21)) 58 54,
   .step (.bin .add 20 (.reg 20) (.lit 1)) 59 59,
   .jump 52,
   .step (.pack 0 [42, 43, 44, 45, 46, 47, 48, 49]) 61 61,
   .step (.pack 1 [33, 34, 35, 36, 37, 38, 39, 40]) 62 62,
   .ret false,
   .step (.endLoans [8]) 9 9,
   .step (.endLoans [8]) 60 60,
   .step (.endLoans [10]) 11 11,
   .step (.endLoans [10]) 60 60,
   .step (.endLoans [12]) 14 14,
   .step (.endLoans [12]) 60 60,
   .step (.endLoans [25]) 50 50,
   .step (.endLoans [31]) 38 38,
   .step (.endLoans [22]) 54 54]

structure Layout (p : Checked) (q : CheckedProc) where
  spine : Target p
  chain : Target p
  repack : Target p
  walk : Spine.Layout p spine.proc
  order : Chain.Layout p chain.proc
  build : Repack.Layout repack.proc
  body : Body q (code spine.name chain.name repack.name) 45

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let a ← target p q 8
  let b ← target p q 10
  let c ← target p q 19
  return ⟨a,b,c,←Spine.inspect p a.proc,←Chain.inspect p b.proc,←Repack.inspect c.proc,
    (←body? q (code a.name b.name c.name) 45).down⟩

variable {v : Arena}

def args (x : Entry.Needle v) (u dst : Arena) :=
  #[some u.object,some dst.object,reg (moving x).n,reg (high x).toNat,reg v.n]

def post (x : Entry.Needle v) (small : Arena) (m : Memory) : Post := fun ok ys after =>
  ∃ u dst, ok=true ∧ ys=args x u dst ∧ after=m ∧ Pieces x small u dst

end ViveProofs.Libraries.BTree.Divide.Bulk
