-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.OwnerSet.Model
import Vive.Core.Reference.Library.WordSet.Write.Replace

/-! Insertion keeps an existing resident. Replacement stores the
    offered identity instead. Both preserve every other lookup. -/
namespace Vive.Core.Reference.Library.OwnerSet.Write
open OwnerKey (Key)
open WordSet.Write (outcome)

private theorem same {x y k : Key} (eq : x.same y) : x.same k=y.same k := by
  unfold Key.same at *
  rw [of_decide_eq_true eq]

def Stores (t u : Table) (k : Key) :=
  u.Valid ∧ ∀ q, u.lookup q=if k.same q then some k else t.lookup q

private theorem introduced {t u : Table} {k : Key} (v : t.Valid) (w : WordSet.Table.Valid u)
    (mem : ∀ x,x∈u.items ↔ x=k ∨ x∈t.items ∧ ¬x.same k) : Stores t u k := by
  have ok : u.Valid := ⟨w,by
    intro x y a b eq
    rcases (mem x).mp a with rfl | ⟨left,no⟩
    · rcases (mem y).mp b with rfl | ⟨_,ne⟩
      · rfl
      · exact (ne (decide_eq_true (of_decide_eq_true eq).symm)).elim
    · rcases (mem y).mp b with rfl | ⟨right,_⟩
      · exact (no eq).elim
      · exact v.distinct left right eq⟩
  refine ⟨ok,fun q => ?_⟩
  by_cases equal : k.same q
  · rw [if_pos equal]
    exact ok.hits.mpr ⟨(mem k).mpr (.inl rfl),equal⟩
  · rw [if_neg equal]
    apply Option.ext
    intro x
    change _=some x ↔ _=some x
    rw [ok.hits,v.hits,mem]
    by_cases yes : x.same q
    · have ne : x≠k := fun e => equal (e ▸ yes)
      have other : ¬x.same k := fun h => equal ((same h) ▸ yes)
      simp [ne,other]
    · simp [yes]

variable (r : WordSet.Write.Request Key)

theorem inserted (ok : (outcome true r).ok) : Stores r.t (outcome true r).t r.key := by
  have v : Table.Valid r.t := r.invariant
  apply introduced v (WordSet.Write.consistent (WordSet.Write.chosen true r))
  intro x
  change x∈(outcome true r).t.items ↔ _
  rw [WordSet.Write.updated r ok]
  constructor
  · rintro (e|live)
    · exact .inl e
    by_cases eq : x.same r.key
    · have yes : x.same r.query := by rw [same eq];exact Table.selection ..
      exact .inl ((v.selected_iff live).mp yes)
    · exact .inr ⟨live,eq⟩
  · exact fun h => h.imp_right And.left

theorem replaced (ok : (outcome true r).ok) : Stores r.t (WordSet.Write.Replace.table r) r.query := by
  have v : Table.Valid r.t := r.invariant
  unfold WordSet.Write.Replace.table
  by_cases hit : r.has
  · rw [if_pos hit]
    have h : r.index=some (WordSet.Write.idx r) := WordSet.Read.found_ ⟨r.toRequest,hit⟩
    have unique (mem : r.query∈r.t.items) : r.query=r.key :=
      (v.selected_iff mem).mp (decide_eq_true rfl)
    apply introduced v (WordSet.Exchange.valid r.valid h r.digest.symm unique)
    intro x
    rw [WordSet.Exchange.members r.valid h]
    by_cases live : x∈r.t.items
    · rw [v.selected_iff live];rfl
    · simp [live]
  · rw [if_neg hit,←r.toRequest.fresh (Bool.eq_false_iff.mpr hit)]
    exact inserted r ok
end Vive.Core.Reference.Library.OwnerSet.Write
