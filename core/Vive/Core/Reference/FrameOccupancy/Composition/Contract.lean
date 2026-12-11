-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Projections
import Vive.Core.Check.SlotNames
import Vive.Core.Requirements.Structural

/-! The physical input and return contracts of a checked procedure. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition
open Check

structure Inputs [Resources] (records : List Record) (d : Proc) (args : Slots) : Prop where
  arity : args.size = d.args.length
  present : ∀ (i : Nat) (slot : Slot), d.args[i]? = some slot → args[i]?.join.isSome = slot.live
  views : ∀ (i : Nat) (a : Slot), d.args[i]? = some a → a.live = true →
    a.ty.isByteView = true → ∃ v, args[i]! = some (.byteView v)
  stored : ∀ (i : Nat) (a : Slot), d.args[i]? = some a → a.live = true →
    ∃ v, args[i]! = some v ∧ Shaped records (layout records a.ty) v

structure Returned (d : Proc) (args : Slots) (ok : Bool) (slots : Slots) : Prop where
  size : slots.size = d.slots.length
  present : ∀ (i : Nat) (a : Slot), d.args[i]? = some a → slots[i]?.join.isSome = d.liveOnExit ok a
  vacant : ∀ (j : Nat) (s : Slot), d.locals[j]? = some s → s.canForget = false →
    s.byteSource.isSome = false → slots[d.args.length+j]?.join = none
  preserved : ∀ (i : Nat) (a : Slot) t, d.args[i]? = some a → a.ty = .ref t → a.origins = none →
    a.live = true → d.liveOnExit ok a = true → slots[i]?.join = args[i]?.join
  slice : ∀ (i : Nat) (a : Slot) t, d.args[i]? = some a → a.ty = .slice t → a.origins = none →
    a.live = true → d.liveOnExit ok a = true → slots[i]?.join = args[i]?.join
  origin : ∀ (i : Nat) (a : Slot) t name j, d.args[i]? = some a → a.ty = .ref t →
    a.exactRoot? = some name → slotIndex d name = .ok j → d.liveOnExit ok a = true → Anchored d args j →
    ∃ root target, args[j]?.join = some root ∧ slots[i]?.join = some (.reference target) ∧
      Projection root (.reference target)

end Vive.Core.Reference.FrameOccupancy.Composition
