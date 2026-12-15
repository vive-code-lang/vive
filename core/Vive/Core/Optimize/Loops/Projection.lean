-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas
import Vive.Analysis.LoopGuard
import Vive.Certification.Traversal

namespace Vive.Core.Loops

/-- Retain the reached set for edge membership and enumerate it in source order. -/
structure Projection where
  private mk ::
  first : Nat
  ordered : Array Nat
  private members : Std.HashSet Nat
  private entry : first ∈ members
  private covers : ∀ pc, pc ∈ members ↔ pc ∈ ordered

namespace Projection

def ofSet (first : Nat) (members : Std.HashSet Nat) : Projection :=
  let pcs := members.insert first
  ⟨first,pcs.toList.mergeSort.toArray,pcs,by simp [pcs],by simp⟩

@[inline] def contains (r : Projection) (pc : Nat) := r.members.contains pc

/-- Check every in-scope obligation against the original array. -/
@[inline] def decideWithin (r : Projection) (xs : Array α) (P : Nat → α → Prop)
    [∀ i x, Decidable (P i x)] : Decidable (Certification.Every xs fun pc x => r.contains pc → P pc x) :=
  decidable_of_iff (r.ordered.all fun pc => (xs[pc]?).all fun x => decide (P pc x)) (by
    simp only [Array.all_eq_true_iff_forall_mem, ← r.covers, Std.HashSet.mem_iff_contains, Certification.Every]
    constructor
    · intro h i x hit live
      simpa [hit] using h i live
    · intro h i live
      cases hit : xs[i]?
      · rfl
      · exact decide_eq_true (h hit live))

def target (r : Projection) := Analysis.LoopVersion.target r.contains

end Projection
end Vive.Core.Loops
