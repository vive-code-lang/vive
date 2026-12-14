-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Split

/-! Replacing the values storage leaves the saved positions valid.
    Restoring the original values reproduces the whole table. -/
namespace Vive.Core.Reference.Library.WordMap.Disjoint.Input
open MapDisjoint (Batch Ticket)
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K] (r : Input K)

theorem index {t : Ticket} (le : i≤r.n) (e : (r.split i).ticket j=some t) : j<i ∧ r.hit j ∧ r.ticket j=t := by
  rw [(r.positions i j le).1] at e
  split at e <;> rename_i h
  · exact ⟨h.1,h.2,Option.some.inj e⟩
  · contradiction

theorem usable (ok : r.stop 0 r.n=r.n) (le : i≤r.n) : (r.split i).Valid := by
  have size : r.n<UInt64.size := r.fit
  have k:= (r.layout i).1;have v:=(r.layout i).2.1
  refine ⟨by omega,by omega,?_,?_⟩
  · intro j t hit
    obtain ⟨lt,h,rfl⟩ := r.index le hit
    exact r.vacancy ok i le j lt h
  · intro j k t u hit atK eq
    obtain ⟨lt,a,rfl⟩ := r.index le hit
    obtain ⟨lb,b,rfl⟩ := r.index le atK
    rcases Nat.lt_trichotomy j k with e|e|e
    · exact False.elim (r.disjoint ok (by omega) e b a (congrArg UInt64.toNat eq))
    · exact e
    · exact False.elim (r.disjoint ok (by omega) e a b (congrArg UInt64.toNat eq.symm))

theorem aligned (le : i≤r.n) : (r.split i).aligned := by
  apply (Batch.exact_positions _).mpr
  intro j
  rw [(r.positions i j le).1,(r.positions i j le).2]
  split <;> rfl

theorem roundtrip (ok : r.stop 0 r.n=r.n) (le : i≤r.n) :
    ((r.split i).refill 0 (r.split i).keys.size).mapOwner=r.map := by
  let y := (r.split i).refill 0 (r.split i).keys.size
  have h : (r.split i).Restored y := Batch.restores (r.usable ok le) (r.aligned le)
  have equiv (j : Nat) : y.cells[j]?=r.blank.cells[j]? := by
    by_cases present : ∃ k<i, r.hit k ∧ r.pos k=j
    · obtain ⟨k,lt,hit,rfl⟩ := present
      obtain ⟨t,v⟩ := r.positions i k le
      rw [if_pos ⟨lt,hit⟩] at t v
      exact (h.placed k _ _ t v).trans (r.original hit).symm
    · have ne (k) (lt : k<i) (hit : r.hit k) : r.pos k≠j := fun e => present ⟨k,lt,hit,e⟩
      rw [h.untouched j ?_,r.same i j ne]
      intro k t hit
      obtain ⟨lt,a,rfl⟩ := r.index le hit
      exact ne k lt a
  have cells : y.cells=r.blank.cells := by
    apply Array.ext
    · simp only [h.layout.2,(r.layout i).2.2.1,blank,Table.buckets_size]
    intro j a b
    simpa only [Array.getElem?_eq_getElem a,Array.getElem?_eq_getElem b,Option.some.injEq] using equiv j
  change y.mapOwner=r.map
  rw [←r.initial]
  simp only [Batch.mapOwner,Batch.buckets,cells,h.layout.1,(r.layout i).2.2.2];rfl

end Vive.Core.Reference.Library.WordMap.Disjoint.Input
