-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerMap.Model
import Vive.Core.Reference.Library.WordMap.Size.Model

/-! Rehashing preserves complete resident keys. This also preserves
    uniqueness by contents and lookup through independently owned queries. -/
namespace Vive.Core.Reference.Library.OwnerMap.Table
variable {K : Type} [ContentKey K] [DecidableEq K]

theorem Valid.equivalent {t u : Table K} (v : t.Valid) (w : WordMap.Table.Valid u)
    (same : ∀ k, u.get k=t.get k) :
    u.Valid ∧ ∀ k, (u.search k).get=(t.search k).get := by
  have entries (x : Pair K) : x∈u.entries ↔ x∈t.entries := by
    cases x with
    | mk a b => rw [WordMap.Table.member,WordMap.Table.member,←w.unique.lookup,←v.full.unique.lookup,same]
  have ok := v.inherited w (fun x => (entries x).mp)
  refine ⟨ok,fun k => ?_⟩
  apply Option.ext
  intro y
  change _=some y ↔ _=some y
  rw [hits ok,entries,hits v]

theorem resized (x : WordMap.Size.Request q K) (v : Valid x.table) :
    Valid x.outcome.table ∧ ∀ k, (search x.outcome.table k).get=(search x.table k).get :=
  v.equivalent x.guarantee.valid x.guarantee.contents

end Vive.Core.Reference.Library.OwnerMap.Table
