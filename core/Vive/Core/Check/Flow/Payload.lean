-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Presence
import Vive.Core.Check.PlaceLoans.Build
import Vive.Core.Check.FlowTrace
import Vive.Core.Check.Flow.Promotion

/-! The slot array, parent indices and both masks stay synchronized at entry,
    across a join, during window promotion and on emitted edges. -/

namespace Vive.Core.Check.Flow

structure Shaped (c : Config) (s : Live) : Prop where
  width : s.size = c.slots.size
  placed : Placed c.scope s

structure Carries (c : Config) (input : Payload) : Prop where
  shape : Shaped c input.live
  indexed : c.loanStates → input.loans.Indexed c.places c.slots input.live
  occupied : Agrees false input.occupancy input.live
  cleanup : Agrees true input.cleanup input.live

private theorem entered_slot (hit : entrySlot d slot = .ok state) : ordinary state := by
  unfold entrySlot at hit
  repeat' first | obtain ⟨_,_,hit⟩ := Result.bind_ok hit | split at hit
  all_goals cases Except.ok.inj hit; rfl

theorem entry_ordinary (d : Proc) (ok : d.slots.toArray.mapM (entrySlot d) = .ok live) (i : Nat) : ordinary live[i]! := by
  rw [Array.mapM_eq_mapM_toList,List.toList_toArray] at ok
  cases h : d.slots.mapM (entrySlot d) with
  | error _ => rw [h] at ok; cases ok
  | ok xs =>
    rw [h] at ok
    cases Except.ok.inj ok
    rw [getElem!_def,List.getElem?_toArray]
    cases eq : xs[i]? with
    | none => rfl
    | some t =>
      obtain ⟨_,_,made⟩ := Result.mapM_produced h (List.mem_of_getElem? eq)
      exact entered_slot made

theorem initial_carries (d : Proc) (ok : d.slots.toArray.mapM (entrySlot d) = .ok live) :
    let cfg := setup p d code d.slots.toArray quiet plan materialize
    Carries cfg (initial cfg live).2 := by
  have ordinary := entry_ordinary d ok
  have bits := occupancyOf_agrees live false
  refine ⟨⟨by simpa [initial,setup] using entry_width d ok,fun i => .inl (ordinary i)⟩,?_,bits,?_⟩
  · intro enabled
    simp only [initial,enabled,if_true]
    exact PlaceLoans.ofState_indexed _ _ _
  intro i
  change (occupancyOf live).contains i = bit true live[i]!
  rw [plain_bit (ordinary i)]
  exact bits i

theorem enter_carries (layout : Layout c) (incoming : Carries c v)
    (before : ∀ row, old = some row → Shaped c row)
    (done : enter c pc old v = .ok (some joined)) : Carries c joined := by
  cases old with
  | none => cases Option.some.inj (Except.ok.inj done); exact incoming
  | some row =>
    have origin := before row rfl
    unfold enter at done
    obtain ⟨candidate,loc,done⟩ := Result.bind_ok done
    cases candidate with
    | none => cases done
    | some t =>
      have hit := Result.of_mapError (located loc)
      have width := (joinLive_strict origin.width hit).1
      have placed : Placed c.scope t := origin.placed.join origin.width hit
      cases Option.some.inj (Except.ok.inj done)
      have bits := occupancyOf_agrees t false
      refine ⟨⟨width,placed⟩,?_,bits,?_⟩
      · intro enabled
        simp only [enabled,if_true]
        exact PlaceLoans.ofState_indexed _ _ _
      dsimp only
      split
      · exact occupancyOf_agrees _ _
      exact placed.cleanup layout (Bool.eq_false_iff.mpr (by assumption)) bits

theorem promote_bits (c : Config) (ins : Instr) (input : Payload) :
    (Flow.promote c ins input).occupancy = input.occupancy ∧ (Flow.promote c ins input).cleanup = input.cleanup := by
  unfold Flow.promote
  repeat' split
  all_goals exact ⟨rfl,rfl⟩

private theorem indexed_promote (ok : Carries c input) (enabled : c.loanStates) :
    (promote c ins input).loans.Indexed c.places c.slots (promote c ins input).live := by
  unfold promote
  repeat' split
  all_goals first | exact ok.indexed enabled | exact PlaceLoans.ofState_indexed _ _ _

theorem Carries.promote (ok : Carries c input) (layout : Layout c) : Carries c (Flow.promote c ins input) := by
  have keep := promote_rebases (ins := ins) layout ok.shape.placed
  have width := (promote_width c ins input).trans ok.shape.width
  have bits := promote_bits c ins input
  exact ⟨⟨width,keep.placed ok.shape.placed⟩,indexed_promote ok,bits.1.symm ▸ keep.agrees ok.occupied,bits.2.symm ▸ keep.agrees ok.cleanup⟩

theorem Carries.child (input : Carries c v) (layout : Layout c) (width : row.size = c.slots.size)
    (edit : Edited c.scope op v.live row) : Carries c (Flow.child c v op row) := by
  have placed := edit.placed input.shape.placed
  have occupied := afterOccupancy_agrees input.occupied edit.outside
  refine ⟨⟨width,placed⟩,?_,occupied,?_⟩
  · intro enabled
    simp only [Flow.child,enabled,if_true]
    exact (input.indexed enabled).after edit.width edit.outside
  change Agrees true (if c.places.isSome then afterOccupancy v.cleanup row op true else afterOccupancy v.occupancy row op) row
  split
  · exact afterOccupancy_agrees input.cleanup edit.outside
  exact placed.cleanup layout (Bool.eq_false_iff.mpr (by assumption)) occupied

theorem Sent.carries (layout : Layout c) (initial : Carries c input)
    (sent : Sent c pc input ins additions) :
    ∀ x ∈ additions, Carries c x.2 := by
  cases sent with
  | finish | fault => simp
  | jump => simpa
  | @step op a b yes no h =>
    obtain ⟨left,right⟩ := outcomes_edits initial.shape.width h
    have aReady := initial.child layout (left.width.trans initial.shape.width) left
    have bReady := initial.child layout (right.width.trans initial.shape.width) right
    unfold branches
    split <;> simp [aReady,bReady]

end Vive.Core.Check.Flow
