-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership

namespace Vive.Analysis

/-- Share membership across a traversal, preserving the predicate of the original list. -/
@[inline] def indexedMembers [BEq κ] [Hashable κ] [LawfulBEq κ] (width : Nat) (keys : List κ) :
    {member : κ → Bool // member = keys.contains} := ⟨withMembers width keys id, rfl⟩

@[inline] def decideMembers [BEq κ] [LawfulBEq κ] {keys : List κ}
    (has : {member : κ → Bool // member = keys.contains}) : DecidablePred (· ∈ keys) :=
  fun key => decidable_of_iff (has.val key = true) (by rw [has.property,List.contains_iff_mem])

end Vive.Analysis
