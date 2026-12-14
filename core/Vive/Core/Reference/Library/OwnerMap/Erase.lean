-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerMap.Lookup
import Vive.Core.Reference.Library.WordMap.Remove.Model

/-! Backward shift moves complete residents. Resolving each query
    to its stored key preserves allocation identities and excludes
    only the queried contents. -/
namespace Vive.Core.Reference.Library.OwnerMap.Table
open ContentKey
variable {K : Type} [ContentKey K] [DecidableEq K]
variable {t : Table K}

def erase (t : Table K) (k : K) : Table K := WordMap.Remove.result t (t.selected k)

theorem Valid.remaining (v : t.Valid) (k : K) (x : Pair K) :
    x∈(t.erase k).entries ↔ x∈t.entries ∧ ¬same x.key k := by
  have done := WordMap.Remove.guarantee v.full (t.selected k)
  have live : x∈(t.erase k).entries ↔ x∈t.entries ∧ x.key≠t.selected k := by
    unfold erase
    cases x with
    | mk a b =>
      rw [WordMap.Table.member,WordMap.Table.member,←done.valid.unique.lookup,←v.full.unique.lookup,done.lookup]
      split <;> simp_all
  rw [live]
  by_cases member : x∈t.entries
  · rw [v.selected_iff k member]
  · simp [member]

theorem Valid.erased (v : t.Valid) (k : K) : (t.erase k).Valid :=
  v.inherited (WordMap.Remove.guarantee v.full _).valid (fun y mem => ((v.remaining k y).mp mem).1)

theorem Valid.size (v : t.Valid) (k : K) :
    (t.erase k).width=t.width ∧ (t.erase k).len + (if (t.search k).get.isSome then 1 else 0)=t.len := by
  have done := WordMap.Remove.guarantee v.full (t.selected k)
  rw [v.canonical k,Option.isSome_map']
  exact ⟨done.width,done.count⟩

theorem Valid.lookup (v : t.Valid) (k query : K) :
    ((t.erase k).search query).get=if same query k then none else (t.search query).get := by
  apply Option.ext
  intro y
  change _=some y ↔ _=some y
  rw [hits (v.erased k),v.remaining k]
  by_cases same : same query k
  · rw [if_pos same]
    constructor
    · rintro ⟨⟨_,no⟩,yes⟩
      exact (no (decide_eq_true ((of_decide_eq_true yes).trans (of_decide_eq_true same)))).elim
    · intro h;contradiction
  · rw [if_neg same,hits v]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hit =>
      same (decide_eq_true ((of_decide_eq_true h.2).symm.trans (of_decide_eq_true hit)))⟩,h.2⟩⟩
end Vive.Core.Reference.Library.OwnerMap.Table
