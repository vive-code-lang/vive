-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerSet.Model
import Vive.Core.Reference.Library.WordSet.Relation.Model

/-! Membership across two owners compares key contents.
    A match can name a different allocation in each set. -/
namespace Vive.Core.Reference.Library.OwnerSet
open ContentKey
variable {K : Type} [ContentKey K] [Inhabited K]
private theorem laws (zero : units (default : K) = 0) : WordSet.Relation.Laws K where
  same := by
    change Equivalence (fun x y : K => decide (contents x=contents y)=true)
    simp only [decide_eq_true_eq]
    exact ⟨fun _ => rfl,fun eq => eq.symm,fun a b => a.trans b⟩
  empty := zero

instance : WordSet.Relation.Laws OwnerKey.Key := laws rfl
instance : WordSet.Relation.Laws PackedKey.Key := laws rfl
end Vive.Core.Reference.Library.OwnerSet
