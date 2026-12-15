-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas

namespace Vive.Analysis

abbrev linearMembershipWidth := 32

/-- Specialize a walk over keys. A short walk reads the list directly.
    Wider walks share one set across all queries. -/
abbrev withMembers [BEq κ] [Hashable κ] [LawfulBEq κ]
    (_width : Nat) (keys : List κ) (read : (κ → Bool) → α) :=
  read keys.contains

-- Reuse the default empty table while its buckets can hold every key.
@[noinline, specialize] private def table [BEq κ] [Hashable κ] (keys : List κ) :=
  let size := keys.length
  let initial : Std.HashSet κ := if size ≤ 12 then {} else .emptyWithCapacity size
  initial.insertMany keys

@[inline] private def preparedMembers [BEq κ] [Hashable κ] [LawfulBEq κ]
    (width : Nat) (keys : List κ) (read : (κ → Bool) → α) :=
  if width ≤ linearMembershipWidth then read keys.contains else
    let known := table keys
    read known.contains

@[csimp] private theorem withMembers_eq : @withMembers = @preparedMembers := by
  funext κ α beq hash lawful width keys read
  unfold preparedMembers
  split
  · rfl
  · apply congrArg read
    funext k
    simp only [table,Std.HashSet.contains_insertMany_list]
    split <;> simp

end Vive.Analysis
