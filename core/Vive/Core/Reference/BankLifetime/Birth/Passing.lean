-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Birth.Flow

namespace Vive.Core.Reference.BankLifetime
namespace Birth

open System (Row)
open Table (Flow pair)
open Interleaving.Hosted (Stored)
variable {wait skip ids : List Nat} {ss args parked us : Slots} {rs child : Array Row} {i : Nat}

/-- A repeated scalar actual can appear several times in the callee.
    Each actual carrying a direct owner follows a unique transfer. -/
def Singular (ss : Slots) (ids : List Nat) :=
  ∀ i ∈ ids, ∀ id xs, ss[i]! = some (.owner id xs) → ids.Nodup

theorem Transfer.singular (h : Transfer p q ids) (shape : Stored p q ss) : Singular ss ids := by
  intro i member _ _ owner
  rcases h with unique|free
  · exact unique
  · exact (stored_nonOwning shape (List.all_eq_true.mp free _ member) owner).elim

theorem single (unique : ids.Nodup) : Singular ss ids := fun _ _ _ _ _ => unique

private def path (ids : List Nat) (i : Nat) : Nat ⊕ Nat → Prop
  | .inl j => ids[j]? = some i ∧ ids.Nodup
  | .inr k => k = i ∧ i ∉ ids

private theorem forward (p : path ids i x) (q : path ids i y) : x = y := by
  cases x <;> cases y
  · exact congrArg Sum.inl (Analysis.ListCounts.distinct_position p.2 p.1 q.1)
  · exact (q.2 (List.mem_of_getElem? p.1)).elim
  · exact (p.2 (List.mem_of_getElem? q.1)).elim
  · exact congrArg Sum.inr (p.1.trans q.1.symm)

theorem dispatch (grant : Grants ids req wait) (unique : Singular ss ids) (width : ∀ i ∈ ids, i < rs.size) (apart : Away ids skip)
    (passed : Picked ss ids args) (held : ∀ i ∉ skip ++ ids, parked[i]! = ss[i]!) :
    Flow (frame ss rs wait skip) n
      (pair (frame args (gatherArgs rs ids) req) (frame parked rs wait (skip ++ ids))) n := by
  apply Flow.reindex (path ids) (fun _ _ _ p q => forward p q)
  rintro (j | i) y got
  · change (frame args (gatherArgs rs ids) req).get j = _ at got
    obtain ⟨_,want,r,bank,rfl⟩ := get.mp got
    have inside := (Array.getElem?_eq_some_iff.mp bank).1
    rw [gatherArgs_size] at inside
    let i := ids[j]
    have actual : ids[j]? = some i := getElem?_pos _ j inside
    have member := List.mem_of_getElem? actual
    have room := width i member
    have previous : rs[i]? = some r := by
      rw [Range.gather_actual actual,getElem!_pos rs i room] at bank
      rw [getElem?_pos rs i room]; exact bank
    have grow := passed _ _ actual
    have obtain_ : ids.Nodup := by
      by_cases reserved : j ∈ req
      · exact (grant.at reserved actual).2
      obtain ⟨id,ys,owner⟩ := owner_of_needed want reserved
      obtain ⟨xs,old,_⟩ := grow _ _ owner
      exact unique i member _ _ old
    obtain ⟨x,found,link⟩ := follows (wait := wait) (apart _ member) want previous (fun h => (grant.at h actual).1) grow
    exact ⟨i,x,found,⟨actual,obtain_⟩,link⟩
  · change (frame parked rs wait (skip ++ ids)).get i = _ at got
    obtain ⟨keep,want,r,bank,slot⟩ := get.mp got
    have same := held i keep
    simp only [List.mem_append,not_or] at keep
    rw [same] at want slot
    exact ⟨i,y,get.mpr ⟨keep.1,want,r,bank,slot⟩,⟨rfl,keep.2⟩,.same _ _⟩

theorem receive (allow : Singular (restoreArgs ss ids us) ids)
    (away : Away ids wait) (size : ids.length ≤ child.size) (values : Retains args us) :
    Flow (pair (frame args child []) (frame ss rs wait (skip ++ ids))) n
      (frame (restoreArgs ss ids us) (restoreArgs rs ids child) wait skip) n := by
  apply Flow.reindex (fun j i => route ids i j) (fun _ _ _ p q => backward p q)
  intro i y got
  obtain ⟨keep,want,r,bank,rfl⟩ := get.mp got
  by_cases member : i ∈ ids
  · obtain ⟨j,actual⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨id,ys,live⟩ := owner_of_needed want (away _ member)
    have unique := allow _ member _ _ live
    have room : i < rs.size := by simpa [restoreArgs_size] using (Array.getElem?_eq_some_iff.mp bank).1
    have bound : j < child.size := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp actual).1 size
    rw [Range.restore_unique unique actual room,getElem!_pos child j bound,←getElem?_pos child j bound] at bank
    obtain ⟨x,found,link⟩ := follows (wait := []) (skip := []) (by simp) want bank
      (fun e => (away _ member e).elim) (received values unique actual)
    exact ⟨Sum.inl j,x,found,actual,link⟩
  · rw [Range.restore_unpassed _ _ _ _ member] at bank
    have same : (restoreArgs ss ids us)[i]! = ss[i]! := by
      simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Range.restore_unpassed _ _ _ _ member]
    rw [same] at want ⊢
    exact ⟨Sum.inr i,_,present (by simp [keep,member]) want bank,⟨rfl,member⟩,.same _ _⟩

end Birth

end Vive.Core.Reference.BankLifetime
