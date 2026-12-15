-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Size.Worker
import ViveProofs.Libraries.BTree.Pages.Search
import ViveProofs.Libraries.BTree.Into.Drain

namespace ViveProofs.Libraries.BTree.Divide.Count

open Vive.Core Reference Library IndexedSort Pages

def code (locate count : String) : List Instr :=
  [.step (.borrow 5 0 ⟨true,[1]⟩) 1 1,
   .step (.slen 4 5) 2 2,
   .step (.drop 5) 3 3,
   .step (.cmp .eq (.reg 4) (.lit 0)) 4 7,
   .step (.set 2 (.lit 0)) 5 5,
   .step (.set 3 (.lit 1)) 6 6,
   .ret true,
   .step (.borrow 6 0 ⟨true,[0]⟩) 8 8,
   .step (.borrow 7 0 ⟨true,[1]⟩) 9 9,
   .step (.scalar 8 (.project 0 ⟨true,[3]⟩)) 10 10,
   .step (.set 9 (.reg 8)) 11 11,
   .step (.set 10 (.lit 0)) 12 12,
   .step (.set 11 (.lit 0)) 13 13,
   .step (.cmp .eq (.reg 9) (.lit 0)) 59 14,
   .step (.load 12 6 (.reg 9)) 15 60,
   .step (.clear 13) 16 16,
   .step (.clear 14) 17 17,
   .step (.call locate [] [6, 7, 1, 9, 12, 13, 14] []) 18 61,
   .step (.bin .sub 15 (.reg 12) (.reg 13)) 19 19,
   .step (.cmp .eq (.reg 9) (.reg 8)) 20 21,
   .step (.select .lt 11 (.reg 15) (.reg 13) (.lit 1) (.lit 0)) 21 21,
   .step (.set 16 (.reg 10)) 22 22,
   .step (.select .eq 17 (.reg 11) (.lit 0) (.reg 13) (.reg 15)) 23 23,
   .step (.bin .add 10 (.reg 10) (.reg 17)) 24 24,
   .step (.bin .add 18 (.reg 9) (.lit 10)) 25 25,
   .step (.load 19 6 (.reg 18)) 26 62,
   .step (.cmp .eq (.reg 19) (.lit 0)) 63 28,
   .jump 48,
   .step (.cmp .eq (.reg 11) (.lit 0)) 31 29,
   .step (.bin .add 20 (.reg 13) (.lit 1)) 30 30,
   .jump 32,
   .step (.set 20 (.lit 0)) 32 32,
   .step (.cmp .eq (.reg 11) (.lit 0)) 35 33,
   .step (.bin .add 21 (.reg 12) (.lit 1)) 34 34,
   .jump 36,
   .step (.set 21 (.reg 13)) 36 36,
   .step (.set 22 (.reg 21)) 37 37,
   .step (.set 24 (.reg 20)) 38 38,
   .step (.cmp .lt (.reg 24) (.reg 21)) 39 45,
   .step (.set 23 (.reg 24)) 40 40,
   .step (.bin .add 26 (.reg 18) (.reg 24)) 41 41,
   .step (.load 25 6 (.reg 26)) 42 64,
   .step (.call count [] [6, 25, 10] []) 43 65,
   .step (.bin .add 24 (.reg 24) (.lit 1)) 44 44,
   .jump 38,
   .step (.bin .add 27 (.reg 18) (.reg 13)) 46 46,
   .step (.load 9 6 (.reg 27)) 47 66,
   .jump 13,
   .step (.cmp .eq (.reg 11) (.lit 0)) 51 49,
   .step (.bin .sub 28 (.reg 4) (.reg 10)) 50 50,
   .jump 52,
   .step (.set 28 (.reg 10)) 52 52,
   .step (.bin .sub 29 (.reg 4) (.reg 28)) 53 53,
   .step (.select .lt 30 (.reg 29) (.reg 28) (.reg 29) (.reg 28)) 54 54,
   .step (.select .lt 31 (.reg 29) (.reg 28) (.lit 1) (.lit 0)) 55 55,
   .step (.set 2 (.reg 30)) 56 56,
   .step (.set 3 (.reg 31)) 57 57,
   .ret true,
   .ret false,
   .step (.endLoans [6, 7]) 48 48,
   .step (.endLoans [6, 7]) 58 58,
   .step (.endLoans [6, 7]) 58 58,
   .step (.endLoans [6, 7]) 58 58,
   .step (.endLoans [6, 7]) 27 27,
   .step (.endLoans [6, 7]) 58 58,
   .step (.endLoans [6, 7]) 58 58,
   .step (.endLoans [6, 7]) 58 58]

structure Layout (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) where
  locate : Target p
  count : Target p
  body : Body q (code locate.name count.name) 28
  compare : Locate.Layout p locate.proc key
  size : Size.Layout count

def inspect (p : Checked) (q : CheckedProc) (key : StructuralKeys.Plan) : Option (Layout p q key) := do
  let l ← target p q 17
  let c ← target p q 42
  let body ← body? q (code l.name c.name) 28
  let count ← body? c.proc (Size.code c.name) 8
  return ⟨l,c,body.down,← Locate.inspect p l.proc key,count.down⟩

end ViveProofs.Libraries.BTree.Divide.Count
