-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.State

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

namespace Step

def code (shift : String) : List Instr :=
  [.step (.unpack 0 [4, 5, 6]) 1 1,
   .step (.unpack 5 [14, 15, 7, 8]) 2 2,
   .step (.cmp .eq (.reg 7) (.lit 0)) 18 3,
   .step (.select .eq 21 (.reg 1) (.lit 0) (.reg 7) (.reg 8)) 4 4,
   .step (.bin .sub 21 (.reg 21) (.lit 1)) 5 5,
   .step (.borrow 22 4 ⟨false,[]⟩) 6 6,
   .step (.call shift [] [22, 14, 15, 7, 8, 1] []) 21 21,
   .step (.unpack 4 [16, 18, 17, 9, 10, 11, 12, 13]) 8 8,
   .step (.stake 18 (.reg 21) 19) 9 16,
   .step (.pack 4 [16, 18, 17, 9, 10, 11, 12, 13]) 10 10,
   .step (.unpack 19 [20, 3]) 11 11,
   .step (.bin .sub 6 (.reg 6) (.lit 1)) 12 12,
   .step (.pack 5 [14, 15, 7, 8]) 13 13,
   .step (.pack 0 [4, 5, 6]) 14 14,
   .step (.pack 2 [0, 21, 20]) 15 15,
   .ret true,
   .step (.pack 4 [16, 18, 17, 9, 10, 11, 12, 13]) 17 17,
   .jump 18,
   .step (.pack 5 [14, 15, 7, 8]) 19 19,
   .step (.pack 0 [4, 5, 6]) 20 20,
   .ret false,
   .step (.endLoans [22]) 22 22,
   .jump 7,
   .step (.endLoans [22]) 24 24,
   .jump 18]

structure Layout (p : Checked) (q : CheckedProc) where
  shift : Target p
  body : Body q (code shift.name) 19
  shiftJob : Range.Shift.Layout p shift.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let shift ← target p q 6
  let body ← body? q (code shift.name) 19
  return ⟨shift,body.down,
    ← Range.Shift.inspect p shift.proc⟩

def input (v : Arena) (x : Interval) (s : Paths) (b : Bool) := #[some (iterator v x s),word (dir b),none,none]

def result (v : Arena) (x : Interval) (s : Paths) (b : Bool) (t : Paths) :=
  if x.live then #[none,word (dir b),some (ticketOf v (x.next b) t (x.rank b)),some (v.value (x.rank b))]
  else input v x s b

def start (v : Arena) (x : Interval) (s : Paths) (b : Bool) :=
  (Bank.empty.set 0 (some (iterator v x s))).put 1 (dir b)

def pathFields (v : Arena) (x : Interval) (s : Paths) :=
  [s.front.value,s.back.value,Value.word (Range.ticket v x false).toUInt64,Value.word (Range.ticket v x true).toUInt64]

abbrev slots (v : Arena) (x : Interval) (s : Paths) (u : Bank) :=
  (((u.set 14 (some s.front.value)).set 15 (some s.back.value)).set 7 (reg (Range.ticket v x false))).set 8 (reg (Range.ticket v x true))

theorem dec (i : Nat) : (i+1).toUInt64 - 1 = i.toUInt64 := by
  rw [Nat.toUInt64,UInt64.ofNat_add]; exact UInt64.add_sub_cancel _ _

end Step

end Mutable

end ViveProofs.Libraries.BTree
