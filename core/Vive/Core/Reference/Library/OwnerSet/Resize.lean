-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerSet.Model
import Vive.Core.Reference.Library.WordSet.Rehash.Model

/-! Rebuilding the directory preserves resident order, contents
    and allocation identities even when buckets collide. -/
namespace Vive.Core.Reference.Library.OwnerSet.Table
open ContentKey
variable {K : Type} [ContentKey K] [Inhabited K]

theorem Valid.resized (x : WordSet.Rehash.Input K) (v : Valid x.t) :
    Valid x.result.t ∧ ∀ k, lookup x.result.t k = lookup x.t k := by
  obtain ⟨ok,eq⟩ := WordSet.Rehash.represents x
  refine ⟨⟨ok,?_⟩,fun k => by simp only [lookup,eq]⟩
  rw [eq]
  exact v.distinct

end Vive.Core.Reference.Library.OwnerSet.Table
