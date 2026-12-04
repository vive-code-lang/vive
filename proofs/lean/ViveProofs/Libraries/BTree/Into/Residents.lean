-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Order

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Into

open Traversal
open Range (Interval dir)
open Resident.Stable (Indices)

/-- The original sparse storage has a live pair exactly at each
    rank still in the interval. Spare and consumed cells are vacant. -/
structure Residents (v : Store) (x : Interval) (data : Array (Option Value)) : Prop where
  lo : x.lo ≤ x.hi
  hi : x.hi ≤ v.n
  size : data.size = v.cells.size
  member : ∀ j value, data[j]? = some (some value) ↔ ∃ i, x.has i ∧ j = v.slot i ∧ value = v.pair i

namespace Residents

theorem initial (v : Store) : Residents v ⟨0,v.n⟩ v.cells := by
  refine ⟨Nat.zero_le _,Nat.le_refl _,rfl,?_⟩
  intro j val
  constructor
  · intro eq
    obtain ⟨i,low,rfl⟩ := v.complete j (by simp [eq])
    have same : v.cells[v.slot i]? = some (some (v.pair i)) := v.resident i low
    exact ⟨i,⟨Nat.zero_le _,low⟩,rfl,Option.some.inj (Option.some.inj (eq.symm.trans same))⟩
  · rintro ⟨i,low,rfl,rfl⟩; exact v.resident i low.2

variable {v : Store} {x : Interval} {data : Array (Option Value)} (h : Residents v x data)
include h

theorem rank (here : x.has i) : i < v.n := Nat.lt_of_lt_of_le here.2 h.hi
theorem live_ (here : x.has i) : data[v.slot i]? = some (some (v.pair i)) :=
  (h.member ..).mpr ⟨i,here,rfl,rfl⟩

theorem vacant (no : ¬x.live) (j : Nat) : data[j]?.join = none := by
  cases eq : data[j]? with
  | none => rfl
  | some val =>
    cases val with
    | none => rfl
    | some x =>
      obtain ⟨_,here,_⟩ := (h.member ..).mp eq
      exact (no (Nat.lt_of_le_of_lt here.1 here.2)).elim

theorem fits : x.length < UInt64.size := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) h.hi) v.fit

theorem take (active : x.live) (b : Bool) :
    Residents v (x.next b) (data.set! (v.slot (x.rank b)) none) := by
  let chosen := x.rank b
  have hit : x.pick b = some chosen := by simp [Interval.pick,active,chosen]
  have low := h.rank (x.pick_in hit)
  have inside : v.slot chosen < data.size := by rw [h.size]; exact v.inside low
  have upper := h.hi
  have len : x.lo < x.hi := active
  refine ⟨?_,?_,by simp [h.size],?_⟩
  · cases b <;> simp [Interval.next,active] <;> omega
  · cases b <;> simp [Interval.next,active] <;> omega
  · intro j val
    by_cases eq : v.slot chosen = j
    · subst j
      have del : (data.set! (v.slot chosen) none)[v.slot chosen]? = some none := by simp [inside]
      rw [del]
      constructor
      · intro bad; cases bad
      · rintro ⟨i,here,same,_⟩
        obtain ⟨mem,no⟩ := (x.take_one b i).mp here
        exact (no ((v.unique _ _ low (h.rank mem) same) ▸ hit)).elim
    · have other : (data.set! (v.slot chosen) none)[j]? = data[j]? := by simp [eq]
      rw [other,h.member]
      constructor
      · rintro ⟨i,mem,slot,val⟩
        refine ⟨i,(x.take_one b i).mpr ⟨mem,?_⟩,slot,val⟩
        intro equal
        have same := Option.some.inj (hit.symm.trans equal)
        exact eq (same ▸ slot.symm)
      · rintro ⟨i,mem,slot,val⟩
        exact ⟨i,((x.take_one b i).mp mem).1,slot,val⟩

end Residents

end Into

end ViveProofs.Libraries.BTree
