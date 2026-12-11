-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Arguments
import Vive.Core.Reference.BankLifetime.Arrange

namespace Vive.Core.Reference.BankLifetime
open System (Row)

def Passable (width : Nat) (ids : List Nat) := ids.Nodup ∧ ∀ i ∈ ids, i < width
instance (width ids) : Decidable (Passable width ids) := by unfold Passable; infer_instance

variable {ids skip : List Nat} {ss args parked : Slots} {rs : Array Row} {i j : Nat}

def route (ids : List Nat) (i : Nat) : Nat ⊕ Nat → Prop
  | .inl j => ids[j]? = some i
  | .inr k => k = i ∧ i ∉ ids

private theorem forward (unique : ids.Nodup) (p : route ids i x) (q : route ids i y) : x = y := by
  cases x <;> cases y
  · exact congrArg Sum.inl (Analysis.ListCounts.distinct_position unique p q)
  · exact (q.2 (List.mem_of_getElem? p)).elim
  · exact (p.2 (List.mem_of_getElem? q)).elim
  · exact congrArg Sum.inr (p.1.trans q.1.symm)

theorem backward (p : route ids i x) (q : route ids j x) : i = j := by
  cases x
  · exact Option.some.inj (p.symm.trans q)
  · exact p.1.symm.trans q.1

open Table (pair frame Flow frame_get)

/-- Split a bank table into child arguments and the unpassed part of
    the caller. Passing a window may narrow a byte view. -/
theorem dispatch (allowed : Passable rs.size ids) (apart : ∀ i ∈ ids, i ∉ skip)
    (passed : Picked ss ids args)
    (held : ∀ i ∉ skip ++ ids, parked[i]! = ss[i]!) :
    Flow (frame ss rs skip) n (pair (frame args (gatherArgs rs ids)) (frame parked rs (skip ++ ids))) n := by
  apply Flow.reindex (route ids) (fun _ _ _ p q => forward allowed.1 p q)
  rintro (j | i) ⟨r,v⟩ got
  · change (frame args (gatherArgs rs ids)).get j = _ at got
    obtain ⟨_,bank,slot⟩ := frame_get.mp got
    have inside := (Array.getElem?_eq_some_iff.mp bank).1
    rw [gatherArgs_size] at inside
    let i := ids[j]
    have actual : ids[j]? = some i := getElem?_pos _ j inside
    have member := List.mem_of_getElem? actual
    have room := allowed.2 i member
    have present : rs[i]? = some r := by
      rw [Range.gather_actual actual,getElem!_pos rs i room] at bank
      rw [getElem?_pos rs i room]; exact bank
    refine ⟨i,⟨r,ss[i]!⟩,frame_get.mpr ⟨apart _ member,present,rfl⟩,actual,?_⟩
    cases slot
    exact (passed _ _ actual).since rfl rfl rfl
  · change (frame parked rs (skip ++ ids)).get i = _ at got
    obtain ⟨keep,bank,slot⟩ := frame_get.mp got
    have same := held i keep
    simp only [List.mem_append,not_or] at keep
    exact ⟨i,⟨r,v⟩,frame_get.mpr ⟨keep.1,bank,same.symm.trans slot⟩,⟨rfl,keep.2⟩,.same _ _⟩

theorem received {vals kept : Slots} (retains : Retains vals kept)
    (unique : ids.Nodup) (actual : ids[j]? = some i) :
    Grows vals[j]! (restoreArgs ss ids kept)[i]! := by
  intro token ys owner
  have room : i < ss.size := by simpa [restoreArgs_size] using Ownership.inFrame owner
  have slot := Range.restore_unique (caller := ss) (returned := kept) unique actual room
  apply retains j
  simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,slot] using owner

theorem Picked.recover {us : Slots} (inputs : Picked ss ids args) (matching : Retains args us) (unique : ids.Nodup) :
    Retains ss (restoreArgs (moveArgs ss ids) ids us) := by
  intro i
  by_cases here : i ∈ ids
  · obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp here
    intro token ys held
    obtain ⟨v,prior,more⟩ := received matching unique at_ _ _ held
    obtain ⟨xs,original,extent⟩ := inputs _ _ at_ _ _ prior
    exact ⟨xs,original,Nat.le_trans extent more⟩
  · have same : (restoreArgs (moveArgs ss ids) ids us)[i]! = (moveArgs ss ids)[i]! := by
      simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Range.restore_unpassed _ _ _ _ here]
    rw [same,Ownership.move_at,if_neg here]
    exact .same _

/-- Restore each forwarded position from its matching formal slot.
    The callee can move a private bank into an output position. -/
theorem receive (unique : ids.Nodup) (size : ids.length ≤ child.size)
    (values : Retains args us) :
    Flow (pair (frame args child) (frame ss rs (skip ++ ids))) n
      (frame (restoreArgs ss ids us) (restoreArgs rs ids child) skip) n := by
  apply Flow.reindex (fun j i => route ids i j) (fun _ _ _ p q => backward p q)
  intro i y got
  obtain ⟨keep,bank,slot⟩ := frame_get.mp got
  by_cases member : i ∈ ids
  · obtain ⟨j,actual⟩ := List.mem_iff_getElem?.mp member
    have room : i < rs.size := by simpa [restoreArgs_size] using (Array.getElem?_eq_some_iff.mp bank).1
    have bound : j < child.size := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp actual).1 size
    rw [Range.restore_unique unique actual room,getElem!_pos child j bound,←getElem?_pos child j bound] at bank
    have live := received (ss := ss) values unique actual
    rw [slot] at live
    have pos : (frame args child).get j = some ⟨y.row,args[j]!⟩ := frame_get.mpr ⟨by simp,bank,rfl⟩
    exact ⟨Sum.inl j,_,pos,actual,live.since rfl rfl rfl⟩
  · rw [Range.restore_unpassed _ _ _ _ member] at bank
    have same : ss[i]! = y.value := by
      simpa [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Range.restore_unpassed _ _ _ _ member] using slot
    have pos : (frame ss rs (skip ++ ids)).get i = some y := frame_get.mpr ⟨by simp [member,keep],bank,same⟩
    exact ⟨Sum.inr i,y,pos,⟨rfl,member⟩,.same _ _⟩

end Vive.Core.Reference.BankLifetime
