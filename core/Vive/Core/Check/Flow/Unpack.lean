-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Edits

/-! Opening an aggregate edits its own home and its declared fields.
    A resource partition remains rooted at the original nominal slot. -/
namespace Vive.Core.Check.Flow.Edits

open Result

private theorem partition_update (prev : Edited c op s t) (at_ : touches op i)
    (layout : (c.slot i).ty = .named name args) (opened : partition c.slot i fields) :
    Edited c op s (t.set! i (.partitioned roots release)) :=
  prev.update at_ (.inr ⟨⟨_,_,layout⟩,⟨_,opened⟩⟩)

private theorem payload :
    Ensures (Edited c (.unpack src fields) s) (openPayload c s src fields (partition c.slot src fields)) := by
  let op : Op := .unpack src fields
  have target : touches op src := by simp [op]
  have items : ∀ i ∈ fields, touches op i := fun _ h => by simp [op,h]
  have base : Edited c op s (mark s src false) := Edited.mark .refl target false
  have ready := base.mark_all items true
  simp only [openPayload,pure_bind]
  repeat' first
    | exact out ready
    | exact out ((partition_update base target (by assumption) (by assumption)).mark_all items true)
    | apply with_result; intro _ _
    | split

private theorem positions (count : Arity c.program c.decl src fields) (prior : Edited c (.unpack src fields) s row) :
    Ensures (Edited c (.unpack src fields) s) (openPositions c s row src fields) := by
  let op : Op := .unpack src fields
  have items : ∀ i ∈ fields, touches op i := fun _ h => by simp [op,h]
  have nested (r) (xs) (hit : nestedPositions c.program c.decl s src r fields = .ok xs) :
      ∀ e ∈ xs, touches op e.1 := fun _ h => items _ (nested_member hit h)
  have pairs (a b) (xs) (hit : pairedMembers c.program c.decl src a b fields = .ok xs) :
      ∀ e ∈ xs, touches op e.1 := fun _ h => items _ (paired_member count hit h)
  have borrowed (p : Nat → Bool) (r) (v : Live) (hv : Edited c op s v) :
      Ensures (Edited c op s) ((fields.filter p).foldlM (init := v)
        fun current i => do return current.set! i (← borrowState c.decl s i r)) := by
    apply fold hv
    intro i h current old
    apply with_result
    intro t loan
    exact out (old.put (items _ (List.mem_filter.mp h).1) (borrowed_ordinary loan))
  simp only [openPositions,bind_pure]
  split <;> try exact out prior
  apply with_result
  intro roots _
  split
  · apply with_result; intro _ _
    apply with_result; intro xs done
    exact out (prior.positions (pairs _ _ xs done))
  simp only [pure_bind]
  apply with_result; intro xs done
  have base := prior.positions (nested _ xs done)
  split
  all_goals first | exact borrowed _ _ _ base | apply with_result; intro _ _; exact borrowed _ _ _ base

theorem unpack (count : Arity c.program c.decl src fields) :
    Ensures (Both c (.unpack src fields) s) (transfer c pc held s (.unpack src fields)) := by
  dsimp only [transfer]
  apply unchanged
  have ready : Ensures (Edited c (.unpack src fields) s) (do
      let opened ← openPayload c s src fields (partition c.slot src fields)
      openPositions c s opened src fields) := through payload fun _ h => positions count h
  repeat' first | exact ready | apply with_result; intro _ _ | split

end Vive.Core.Check.Flow.Edits
