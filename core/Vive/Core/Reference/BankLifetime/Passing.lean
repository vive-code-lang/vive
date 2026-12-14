-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Rules
import Vive.Core.Reference.BankLifetime.Arguments
import Vive.Core.Reference.BankLifetime.Arrange

namespace Vive.Core.Reference.BankLifetime
open System (Row)

variable {ids skip : List Nat} {ss args parked : Slots} {rs : Array Row} {i j : Nat}

def route (ids : List Nat) (i : Nat) : Nat ⊕ Nat → Prop
  | .inl j => ids[j]? = some i
  | .inr k => k = i ∧ i ∉ ids

/-- Only forwarded banks require distinct actuals. -/
def outgoing (ids : List Nat) (i : Nat) (x : Nat ⊕ Nat) : Prop :=
  match x with
  | .inl _ => route ids i x ∧ ids.Nodup
  | .inr _ => route ids i x

theorem forward (p : outgoing ids i x) (q : outgoing ids i y) : x = y := by
  cases x <;> cases y
  · exact congrArg Sum.inl (Analysis.ListCounts.distinct_position p.2 p.1 q.1)
  · exact (q.2 (List.mem_of_getElem? p.1)).elim
  · exact (p.2 (List.mem_of_getElem? q.1)).elim
  · exact congrArg Sum.inr (p.1.trans q.1.symm)

theorem backward (p : route ids i x) (q : route ids j x) : i = j := by
  cases x
  · exact Option.some.inj (p.symm.trans q)
  · exact p.1.symm.trans q.1

theorem gatheredBank (width : ∀ i ∈ ids, i < rs.size) (got : (gatherArgs rs ids)[j]? = some r) :
    ∃ i, ids[j]? = some i ∧ rs[i]? = some r := by
  simp only [gatherArgs,List.getElem?_toArray,List.getElem?_map] at got
  obtain ⟨i,actual,rfl⟩ := Option.map_eq_some.mp got
  exact ⟨i,actual,by simp [getElem!_pos,width i (List.mem_of_getElem? actual)]⟩

theorem returnedBank {child : Array Row} (unique : ids.Nodup) (actual : ids[j]? = some i)
    (size : ids.length ≤ child.size) (got : (restoreArgs rs ids child)[i]? = some r) :
    child[j]? = some r := by
  have room : i < rs.size := by simpa [restoreArgs_size] using (Array.getElem?_eq_some_iff.mp got).1
  have bound := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp actual).1 size
  simpa [Range.restore_unique unique actual room,getElem!_pos,bound] using got

open Table (pair frame Flow frame_get)

/-- Split a bank table into child arguments and the unpassed part of
    the caller. Passing a window may narrow a byte view. -/
theorem dispatch (allowed : Passable rs.size ids) (apart : ∀ i ∈ ids, i ∉ skip)
    (passed : Picked ss ids args)
    (held : ∀ i ∉ skip ++ ids, parked[i]! = ss[i]!) :
    Flow (frame ss rs skip) n (pair (frame args (gatherArgs rs ids)) (frame parked rs (skip ++ ids))) n := by
  apply Flow.reindex (outgoing ids) (fun _ _ _ p q => forward p q)
  rintro (j | i) ⟨r,v⟩ got
  · change (frame args (gatherArgs rs ids)).get j = _ at got
    obtain ⟨_,bank,slot⟩ := frame_get.mp got
    obtain ⟨i,actual,present⟩ := gatheredBank allowed.2 bank
    have member := List.mem_of_getElem? actual
    refine ⟨i,⟨r,ss[i]!⟩,frame_get.mpr ⟨apart _ member,present,rfl⟩,⟨actual,allowed.1⟩,?_⟩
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
  simpa [CallInventory.value_eq_join,slot] using owner

theorem Picked.recover {us : Slots} (inputs : Picked ss ids args) (matching : Retains args us) (unique : ids.Nodup) :
    Retains ss (restoreArgs (moveArgs ss ids) ids us) := by
  intro i
  by_cases here : i ∈ ids
  · obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp here
    intro token ys held
    obtain ⟨v,prior,more⟩ := received matching unique at_ _ _ held
    obtain ⟨xs,original,extent⟩ := inputs _ _ at_ _ _ prior
    exact ⟨xs,original,Nat.le_trans extent more⟩
  · rw [Slots.read_congr (Range.call_other _ _ _ _ here)]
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
    have bank := returnedBank unique actual size bank
    have live := received (ss := ss) values unique actual
    rw [slot] at live
    have pos : (frame args child).get j = some ⟨y.row,args[j]!⟩ := frame_get.mpr ⟨by simp,bank,rfl⟩
    exact ⟨Sum.inl j,_,pos,actual,live.since rfl rfl rfl⟩
  · rw [Range.restore_unpassed _ _ _ _ member] at bank
    rw [Slots.read_congr (Range.restore_unpassed _ _ _ _ member)] at slot
    have pos : (frame ss rs (skip ++ ids)).get i = some y := frame_get.mpr ⟨by simp [member,keep],bank,slot⟩
    exact ⟨Sum.inr i,y,pos,⟨rfl,member⟩,.same _ _⟩

end Vive.Core.Reference.BankLifetime
