-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Workers

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency Vive.Surface.Concurrency.WorkerGraph

private theorem find (xs : List CheckedFunction) (prior : Index)
    (get : (xs.foldl (fun m f => m.insert f.decl.name.text f) prior)[n]? = some fn) :
    prior[n]? = some fn ∨ fn ∈ xs ∧ fn.decl.name.text = n := by
  induction xs generalizing prior with
  | nil => exact .inl get
  | cons f xs ih =>
    rcases ih _ get with old | ⟨mem,name⟩
    · simp only [Std.HashMap.getElem?_insert] at old
      split at old
      next same => cases Option.some.inj old; exact .inr ⟨.head _,beq_iff_eq.mp same⟩
      next => exact .inl old
    · exact .inr ⟨.tail _ mem,name⟩

theorem indexed (m : CheckedModule) (got : (index m)[name]? = some f) :
    f ∈ m.functions ∧ f.decl.name.text = name := by
  rw [index,←Array.foldl_toList] at got
  simpa using find _ _ got

end ViveProofs.Scheduling.Workers
