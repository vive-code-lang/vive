-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Array

namespace Vive.Analysis.Indexed

/-- Keep the original position alongside each decoded value. -/
abbrev entries (items : Array α) (read : α → Option β) :=
  filterMapArray items fun i x => (read x).map (i,·)

theorem mem_entries {items : Array α} {read : α → Option β} :
    (i,y) ∈ entries items read ↔ ∃ x, items[i]? = some x ∧ read x = some y := by
  simp [entries,filterMapArray,List.mem_zipIdx_iff_getElem?,Option.map_eq_some']

end Vive.Analysis.Indexed
