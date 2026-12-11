-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable

namespace Vive.Analysis.Reachable

/-- Check that every reachable transition succeeds. Keep the visited
    index for cycles and propagate the first error, without building a
    discovery list just to construct the proof. -/
def certifyFromRoots [BEq α] [Hashable α] [LawfulBEq α]
    (roots : List α) (edges : α → Except String (List α)) :
    Except String (PLift (∀ ⦃x⦄, Reach roots edges x → ∃ next, edges x = .ok next)) :=
  match scan : foldFromRoots roots id edges (fun _ _ => ()) () with
  | .error e => .error e
  | .ok _ => .ok ⟨by
    intro x reached
    obtain ⟨_,order,_⟩ := foldFromRoots_order scan
    obtain ⟨_,coverage,closed⟩ := reachableFromRoots_exact order
    obtain ⟨next,step,_⟩ := closed x ((coverage x).mpr reached)
    exact ⟨next,step⟩⟩

end Vive.Analysis.Reachable
