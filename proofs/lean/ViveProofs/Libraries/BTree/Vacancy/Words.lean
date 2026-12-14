-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Vacancy.Model
import ViveProofs.Libraries.BTree.Range.Receipts

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Vacancy

open Resident.Stable (Indices)
open Resident.Stable.Scratch (fresh permits grant deny size_fresh retire)
open Resident.KeySort.Planning (identity)
open Traversal

namespace Words

def code : List Instr :=
  [.step (.bin .shr 2 (.reg 0) (.lit 2)) 1 1,
   .step (.cmp .le (.reg 2) (.lit 18446744073709551612)) 2 6,
   .step (.bin .add 3 (.reg 2) (.lit 3)) 3 3,
   .step (.cmp .le (.reg 3) (.lit 922337203685477580)) 4 6,
   .step (.bin .mul 1 (.reg 3) (.lit 20)) 5 5,
   .ret true,
   .ret false]

def regions (n : Nat) := n / 4 + 3
def words (n : Nat) := if n = 0 then 0 else regions n * 20
abbrev maximum := 922337203685477580
abbrev fits (cap : Nat) := regions cap ≤ maximum
def value (cap : Nat) := if fits cap then reg (regions cap * 20) else none

theorem bound {n : Nat} (h : n < UInt64.size) : regions n < UInt64.size := by
  unfold regions UInt64.size at *
  omega

theorem allowed (h : fits cap) : words cap < UInt64.size := by
  unfold words
  split
  · decide
  · unfold fits maximum at h
    unfold UInt64.size
    omega

theorem enough (nz : cap ≠ 0) : 40 ≤ words cap := by simp [words,regions,nz]; omega

def args (cap : Nat) (out : Option Value) := #[reg cap,out]

theorem worker (body : Body q code 2) (width : cap < UInt64.size) :
    ∃ cost, Returns p pol cost (Machine.frame q (args cap none)) m (decide (fits cap)) (args cap (value cap)) m := by
  apply Produces.returns
  refine Produces.start body (n:=4) (s:=Bank.empty.set 0 (reg cap)) ?_ rfl
  refine At.bin (body.site 0) (show cap.toUInt64 >>> 2 = (cap/4).toUInt64 from shifted width 2 (by decide)) rfl ?_
  have rows : cap/4 ≤ 18446744073709551612 := by unfold UInt64.size at width; omega
  refine Resident.testLE (body.site 1) (Nat.lt_of_le_of_lt rows (by decide))
    (show 18446744073709551612 < UInt64.size by decide) rfl rfl ?_ (by intro bad; omega)
  intro _
  refine At.bin (body.site 2) (add (cap/4) 3) rfl ?_
  refine Resident.testLE (body.site 3) (bound width) (show maximum < UInt64.size by decide) rfl rfl ?_ ?_
  · intro h
    have ok : fits cap := h
    refine At.bin (body.site 4) (show (regions cap).toUInt64 * 20 = (regions cap * 20).toUInt64 by simp) rfl ?_
    refine At.finish (body.site 5) (args cap (reg (regions cap*20))) rfl ?_
    simp [Post.exact,value,ok]
  · intro h
    have no : ¬fits cap := Nat.not_le.mpr h
    refine At.finish (body.site 6) (args cap none) rfl ?_
    simp [Post.exact,value,no]

end Words

end Vacancy

end ViveProofs.Libraries.BTree
