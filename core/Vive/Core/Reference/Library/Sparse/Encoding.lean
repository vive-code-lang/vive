-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Sparse.Sweep

/-! A sparse word or record representation can encode
    resident payloads and omit trailing vacant slots in the
    logical sequence. Trivially released values preserve memory. -/
namespace Vive.Core.Reference.Library.Sparse

def encode (s : List (Option α)) (v : α → Value) (n : Nat) : Row :=
  s.map (Option.map v) ++ List.replicate n none
theorem elements (s : List (Option α)) (v : α → Value) (n) :
    items (encode s v n) = (s.filterMap id).map v := by
  induction s with
  | nil => simp [items,encode]
  | cons x xs ih =>
    cases x
    · exact ih
    · exact congrArg (List.cons _) ih
theorem quantity (s : List (Option α)) (v : α → Value) (n) :
    count (encode s v n) = (s.filterMap id).length := by simp [count,elements]
theorem extent (s : List (Option α)) (v : α → Value) (n) :
    (encode s v n).length = s.length+n := by simp [encode]
theorem inert (s : List (Option α)) (v : α → Value) (n) (m) (ok : ∀ x m, release (v x) m=m) :
    dispose (encode s v n) m = m := by
  have all_ (xs : List α) (mem : Memory) : (xs.map v).foldl (fun m x => release x m) mem=mem := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons,List.foldl_cons,ok,ih]
  rw [dispose,elements,all_]

end Vive.Core.Reference.Library.Sparse
