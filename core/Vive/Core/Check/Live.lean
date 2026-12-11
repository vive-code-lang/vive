-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans.State

/-! Definite occupancy and single-slot updates in a logical frame. -/
namespace Vive.Core

def SlotState.present : SlotState → Option Bool
  | .vacant => some false | .maybeScalar | .partitioned .. => none | _ => some true

abbrev Check.Live := Array SlotState

open Check

def Check.mark (s : Live) (i : Nat) (live : Bool) : Live := s.set! i (if live then .live else .vacant)

@[simp] private theorem mark_size (s : Live) (i : Nat) (live : Bool) :
    (mark s i live).size = s.size := by simp [mark,Array.set!]

/-- Straight-line scalar assignments often leave occupancy unchanged. Share
    that state with the predecessor instead of copying the entire frame. -/
private def updateMark (s : Live) (i : Nat) (live : Bool) : Live :=
  let value := if live then SlotState.live else .vacant
  if h : i < s.size then
    if s[i] == value then s else s.set i value h
  else s.set! i value

@[csimp] private theorem mark_eq_update : mark = updateMark := by
  funext s i live
  let v := if live then SlotState.live else .vacant
  change s.set! i v = if h : i < s.size then (if s[i] == v then s else s.set i v h) else s.set! i v
  by_cases h : i < s.size
  · simp only [dif_pos h]
    split
    · rename_i same
      rw [← beq_iff_eq.mp same]
      simp [Array.set!, Array.setIfInBounds, h]
    · simp [Array.set!, Array.setIfInBounds, h]
  · simp [h]

end Vive.Core
