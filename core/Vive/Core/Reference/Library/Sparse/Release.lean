-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Sparse.Row
namespace Vive.Core.Reference.Library.Sparse

/-- Releasing an exhausted iterator frees only its empty backing. -/
theorem releaseCursor (n : Nat) (pos : UInt64) (m : Memory) :
    release (.record [blank n,.word pos]) m={m with held:=m.held-n} := by
  let f := fun (cell : Option Value) (m : Memory) => match _selected : cell with
    | none => m
    | some v => release v m
  have inert (i : Nat) (m : Memory) : (List.replicate i none).foldr f m=m := by
    induction i with
    | zero => rfl
    | succ i ih => rw [List.replicate_succ,List.foldr_cons,ih]
  simp only [blank,release,List.foldr_cons,List.foldr_nil]
  change (Array.replicate n none).foldr f _ = _
  rw [←Array.foldr_toList,Array.toList_replicate,inert,Array.size_replicate]

end Vive.Core.Reference.Library.Sparse
