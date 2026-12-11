-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas

namespace Vive.Analysis

/-- Specialize a walk over keys. A short walk reads the list directly.
    Wider walks share one set across all queries. -/
abbrev withMembers [BEq κ] [Hashable κ] [LawfulBEq κ]
    (_width : Nat) (keys : List κ) (read : (κ → Bool) → α) :=
  read keys.contains

@[inline] private def preparedMembers [BEq κ] [Hashable κ] [LawfulBEq κ]
    (width : Nat) (keys : List κ) (read : (κ → Bool) → α) :=
  if width ≤ 32 then read keys.contains else
    let known := Std.HashSet.ofList keys
    read known.contains

@[csimp] private theorem withMembers_eq : @withMembers = @preparedMembers := by
  funext κ α beq hash lawful width keys read
  unfold preparedMembers
  split
  · rfl
  · exact congrArg read (funext fun _ => Std.HashSet.contains_ofList.symm)

end Vive.Analysis
