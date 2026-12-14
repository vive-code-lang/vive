-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerSet.Model
import Vive.Core.Reference.Library.WordSet.Relation.Model

/-! Membership across two owners compares key contents.
    A match can name a different allocation in each set. -/
namespace Vive.Core.Reference.Library.OwnerSet
open OwnerKey (Key)
instance : WordSet.Relation.Laws Key where
  same := by
    change Equivalence (fun x y : Key => decide (x.cells.toList=y.cells.toList)=true)
    simp only [decide_eq_true_eq]
    exact ⟨fun _ => rfl,fun eq => eq.symm,fun a b => a.trans b⟩
  empty := rfl
end Vive.Core.Reference.Library.OwnerSet
