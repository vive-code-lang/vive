-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Closure
import Vive.Core.Check.Flow.MaskProof
import Vive.Core.Check.Join.Order

/-! The final source table is closed under the outgoing edges of
    every latest expansion. The raw order gives exact bits at
    non-forgettable slots and permits loss of scalar certainty. -/
namespace Vive.Core.Check.Flow

theorem Configured.routes (cfg : Configured c) (bound : InRange c) : Routes c := by
  obtain ⟨_,_,_,_,_,rfl⟩ := cfg
  exact setup_routes bound

theorem Configured.width (cfg : Configured c) (hit : c.slots.mapM (entrySlot c.scope.decl) = .ok s) :
    s.size = c.slots.size := by
  obtain ⟨p,d,_,_,_,rfl⟩ := cfg
  change s.size = d.slots.toArray.size
  simpa using entry_width d hit

def Includes (c : Config) (le : Live → Live → Prop) (t : Arrivals) :=
  ∃ s, c.slots.mapM (entrySlot c.scope.decl) = .ok s ∧ Closed c le (initial c s).2 t

theorem Includes.send (cover : Includes c le t) (hit : t pc = some v) (send : Issues c pc v xs) (mem : e ∈ xs) :
    Subsumes le t e := by
  obtain ⟨_,_,closed⟩ := cover
  exact closed.send hit send mem

theorem Trace.includes (trace : Trace c out t) (bound : InRange c) (order : FrameOrder c)
    (start : ∀ s, c.slots.mapM (entrySlot c.scope.decl) = .ok s → order.valid 0 s) :
    ValidTable order t ∧ Includes c order.le t := by
  obtain ⟨s,_,_,entry,run,rfl,_⟩ := trace.run
  have here : order.valid 0 (initial c s).2.live := start s entry
  obtain ⟨all,cover⟩ := closes (trace.configured.routes bound) order here run
  exact ⟨all,s,entry,cover⟩

theorem Trace.valid (trace : Trace c out t) (order : FrameOrder c)
    (start : ∀ s, c.slots.mapM (entrySlot c.scope.decl) = .ok s → order.valid 0 s) :
    ValidTable order t := by
  obtain ⟨s,_,_,entry,run,rfl,_⟩ := trace.run
  exact valid_inputs order (show order.valid 0 (initial c s).2.live from start s entry) run

theorem Recorded.valid_includes (data : Recorded c out t) (order : FrameOrder c)
    (start : ∀ s, c.slots.mapM (entrySlot c.scope.decl) = .ok s → order.valid 0 s)
    (inside : ∀ pc row, order.valid pc row → pc < c.code.size) :
    ValidTable order t ∧ Includes c order.le t := by
  have table := data.trace.valid order start
  have bound : InRange c := by
    intro i reached
    obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp ((data.active _).mpr reached)
    exact inside _ _ (table _ _ found)
  exact data.trace.includes bound order start

def sourceOrder (c : Config) : FrameOrder c where
  valid _ s := s.size = c.slots.size
  le := Join.Covers c.slots
  refl _ := Join.Covers.refl
  trans := Join.Covers.trans
  merge w _ h := Join.covers_merge w h
  sends w hit := hit.width ((promote_width ..).trans w)

theorem Recorded.includes (data : Recorded c out t) (bound : InRange c) : Includes c (Join.Covers c.slots) t :=
  (data.trace.includes bound (sourceOrder c) (fun _ h => data.trace.configured.width h)).2

private theorem read_bit (r : Typing.reader s) : bit part s := by
  cases s <;> first | rfl | contradiction

theorem merged_bit (h : Join.Below slot n x y) (part : Bool) :
    bit part x = bit part y ∨ (slot.canForget ∧ bit part y = false) := by
  rcases h with rfl | ⟨can,rfl⟩ | ⟨_,_,rfl,rfl⟩ | ⟨read,_,plain,_⟩
  · exact .inl rfl
  · exact .inr ⟨can,by cases part <;> rfl⟩
  · exact .inl rfl
  exact .inl ((read_bit read).trans (read_bit plain.1).symm)

/-- The final destination subsumes every child sent by a final
    source frame. Each definite occupancy bit is true on that child.
    Any disagreement requires permission to forget the slot. -/
theorem Recorded.successor (data : Recorded c out t) (bound : InRange c)
    (source : t pc = some v) (sent : Issues c pc v xs) (child : e ∈ xs) :
    ∃ next, t e.1 = some next ∧ Marks c.scope.decl out e.1 next.live ∧
      Join.Covers c.slots e.2.live next.live ∧
      ∀ i < c.slots.size, ∀ k, bit k e.2.live[i]! = bit k next.live[i]! ∨
        (c.slots[i]!.canForget ∧ bit k next.live[i]! = false) := by
  obtain ⟨v,h,weak⟩ := (data.includes bound).send source sent child
  have reach := (data.active _).mp (Option.isSome_iff_exists.mpr ⟨_,h⟩)
  exact ⟨v,h,data.marks _ (bound reach) v h,weak,fun i hi k => merged_bit (weak i hi) k⟩

end Vive.Core.Check.Flow
