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
   .step (.bin .add 1 (.reg 2) (.lit 3)) 2 2,
   .step (.cmp .le (.reg 1) (.lit 922337203685477580)) 3 5,
   .step (.bin .mul 1 (.reg 1) (.lit 20)) 4 4,
   .ret true,
   .ret false]

def regions (n : Nat) := n / 4 + 3
def words (n : Nat) := if n = 0 then 0 else regions n * 20
abbrev maximum := 922337203685477580
abbrev fits (cap : Nat) := regions cap ≤ maximum
def value (cap : Nat) := if fits cap then regions cap * 20 else regions cap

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

def args (cap initial : Nat) := #[reg cap,reg initial]

theorem worker (body : Body q code 1) (width : cap < UInt64.size) (i : Nat) :
    ∃ cost, Returns p pol cost (Machine.frame q (args cap i)) m (decide (fits cap)) (args cap (value cap)) m := by
  apply StructuralKeys.Owned.returns
  refine Produces.start body (n:=3) (s:=(Bank.empty.set 0 (reg cap)).set 1 (reg i)) ?_ rfl
  refine At.compute (body.site 0) 2 (show cap.toUInt64 >>> 2 = (cap/4).toUInt64 from shifted width 2 (by decide)) rfl ?_
  refine At.compute (body.site 1) 1 (add (cap/4) 3) rfl ?_
  refine Resident.testLE (body.site 2) (bound width) (show maximum < UInt64.size by decide) rfl rfl ?_ ?_
  · intro h
    have ok : fits cap := h
    refine At.compute (body.site 3) 1 (show (regions cap).toUInt64 * 20 = (regions cap * 20).toUInt64 by simp) rfl ?_
    refine At.finish (body.site 4) (args cap (regions cap*20)) rfl ?_
    simp [StructuralKeys.Owned.output,value,ok]
  · intro h
    have no : ¬fits cap := Nat.not_le.mpr h
    refine At.finish (body.site 5) (args cap (regions cap)) rfl ?_
    simp [StructuralKeys.Owned.output,value,no]

end Words

end Vacancy

end ViveProofs.Libraries.BTree
