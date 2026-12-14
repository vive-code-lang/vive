-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.State

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

namespace Step

def code (shift : String) : List Instr :=
  [.step (.unpack 0 [11, 12, 13]) 1 1,
   .step (.unpack 11 [18, 19, 20, 21, 22, 23, 24, 25]) 2 2,
   .step (.unpack 12 [14, 15, 16, 17]) 3 3,
   .step (.set 4 (.reg 16)) 4 4,
   .step (.cmp .eq (.reg 16) (.lit 0)) 5 9,
   .step (.pack 11 [18, 19, 20, 21, 22, 23, 24, 25]) 6 6,
   .step (.pack 12 [14, 15, 16, 17]) 7 7,
   .step (.pack 0 [11, 12, 13]) 8 8,
   .ret false,
   .step (.cmp .eq (.reg 1) (.lit 0)) 10 12,
   .step (.set 6 (.reg 16)) 11 11,
   .jump 13,
   .step (.set 6 (.reg 17)) 13 13,
   .step (.bin .sub 5 (.reg 6) (.lit 1)) 14 14,
   .step (.pack 11 [18, 19, 20, 21, 22, 23, 24, 25]) 15 15,
   .step (.borrow 7 11 ⟨false,[]⟩) 16 16,
   .step (.unpack 11 [18, 19, 20, 21, 22, 23, 24, 25]) 17 17,
   .step (.call shift [] [7, 14, 15, 16, 17, 1] []) 27 27,
   .step (.stake 19 (.reg 5) 8) 19 5,
   .step (.unpack 8 [9, 3]) 20 20,
   .step (.set 10 (.reg 13)) 21 21,
   .step (.bin .sub 13 (.reg 13) (.lit 1)) 22 22,
   .step (.pack 11 [18, 19, 20, 21, 22, 23, 24, 25]) 23 23,
   .step (.pack 12 [14, 15, 16, 17]) 24 24,
   .step (.pack 0 [11, 12, 13]) 25 25,
   .step (.pack 2 [0, 5, 9]) 26 26,
   .ret true,
   .step (.endLoans [7]) 18 18]

structure Layout (p : Checked) (q : CheckedProc) where
  shift : Target p
  body : Body q (code shift.name) 22
  shiftJob : Range.Shift.Layout p shift.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let shift ← target p q 17
  let body ← body? q (code shift.name) 22
  return ⟨shift,body.down,
    ← Range.Shift.inspect p shift.proc⟩

def input (v : Arena) (x : Interval) (s : Paths) (b : Bool) := #[some (iterator v x s),word (dir b),none,none]

def result (v : Arena) (x : Interval) (s : Paths) (b : Bool) (t : Paths) :=
  if x.live then #[none,word (dir b),some (ticketOf v (x.next b) t (x.rank b)),some (v.value (x.rank b))]
  else input v x s b

def start (v : Arena) (x : Interval) (s : Paths) (b : Bool) :=
  (Bank.empty.set 0 (some (iterator v x s))).put 1 (dir b)

abbrev slots (v : Arena) (x : Interval) (s : Paths) (u : Bank) :=
  (((u.set 14 (some s.front.value)).set 15 (some s.back.value)).set 16 (reg (Range.ticket v x false))).set 17 (reg (Range.ticket v x true))

theorem dec (i : Nat) : (i+1).toUInt64 - 1 = i.toUInt64 := by
  rw [Nat.toUInt64,UInt64.ofNat_add]; exact UInt64.add_sub_cancel _ _

end Step

end Mutable

end ViveProofs.Libraries.BTree
