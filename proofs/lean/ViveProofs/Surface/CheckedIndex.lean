-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.CheckedIndex

namespace ViveProofs.Surface.CheckedIndex
open Vive.Surface

/-- Every successful lookup came from the checked array under the name requested. -/
theorem member {fs : Array CheckedFunction} {k : String} (hit : (checkedIndex fs)[k]? = some f) :
    f ∈ fs ∧ f.decl.name.text = k := by
  let contains (m : FunctionIndex) := m[k]? = some f → f ∈ fs ∧ f.decl.name.text = k
  suffices contains (checkedIndex fs) from this hit
  unfold checkedIndex
  rw [← Array.foldl_toList]
  apply List.foldlRecOn (motive := contains)
  · simp [contains]
  intro m old g seen lookup
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq] at lookup
  split at lookup
  · cases Option.some.inj lookup
    exact ⟨Array.mem_toList.mp seen,by assumption⟩
  · exact old lookup

private theorem keys (rows : List CheckedFunction) (init : FunctionIndex) (k : String) :
    k ∈ rows.foldl (fun a f => a.insert f.decl.name.text f) init ↔ k ∈ init ∨ ∃ f ∈ rows, f.decl.name.text = k := by
  induction rows generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [Std.HashMap.mem_insert,List.mem_cons,or_and_right,exists_or,exists_eq_left,beq_iff_eq]
    rw [or_assoc,or_left_comm]

/-- The indexed names cover exactly the input rows, even without a uniqueness premise. -/
theorem named (fs : Array CheckedFunction) (k : String) :
    k ∈ checkedIndex fs ↔ ∃ f ∈ fs, f.decl.name.text = k := by
  simp [checkedIndex,←Array.foldl_toList,keys]

end ViveProofs.Surface.CheckedIndex
