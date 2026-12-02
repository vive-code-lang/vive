-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Core.Destination

/-- The byte states in a write-once arena. Only the exclusive owner can
    finish an arena and inspect its residents after the last view ends. -/
inductive Cell (α : Type) where
  | vacant
  | reserved
  | filled (item : α)
  deriving Inhabited

def claim? (cells : Array (Cell α)) (i : Nat) : Option (Array (Cell α)) :=
  match cells[i]? with
  | some .vacant => some (cells.setIfInBounds i .reserved)
  | _ => none

def settle (cells : Array (Cell α)) (i : Nat) (payload : Option α) :=
  cells.setIfInBounds i (payload.elim .vacant .filled)

def finish (cells : Array (Cell α)) : Array (Option α) :=
  cells.map fun | .filled v => some v | _ => none

theorem reserved {cells held : Array (Cell α)} (h : claim? cells i = some held) :
    cells[i]? = some .vacant ∧ held[i]? = some .reserved := by
  unfold claim? at h
  split at h
  next hit =>
    cases Option.some.inj h
    have bound := (Array.getElem?_eq_some_iff.mp hit).1
    exact ⟨hit, by simp [bound]⟩
  next => cases h

theorem excludes_second {cells held : Array (Cell α)} (h : claim? cells i = some held) :
    claim? held i = none := by
  simp [claim?, (reserved h).2]

theorem settle_other {cells : Array (Cell α)} (away : i ≠ j) (payload : Option α) :
    (settle cells i payload)[j]? = cells[j]? := by
  simp [settle, Array.getElem?_setIfInBounds_ne, away]

theorem settle_commute (cells : Array (Cell α)) (away : i ≠ j) (x y : Option α) :
    settle (settle cells i x) j y = settle (settle cells j y) i x :=
  Array.setIfInBounds_comm _ _ away

theorem settled_value {cells : Array (Cell α)} (held : cells[i]? = some .reserved)
    (payload : Option α) : (finish (settle cells i payload))[i]? = some payload := by
  have bound := (Array.getElem?_eq_some_iff.mp held).1
  cases payload <;> simp [finish, settle, bound]

end Vive.Core.Destination
