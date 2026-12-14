import Vive.Core.Compaction.Unread

/-! Cursor state and operations used by reference execution. -/
namespace Vive.Core

/-- The kept prefix and unread suffix own all live elements of a compaction
    cursor. Consuming a suffix element opens one slot for a later keep. -/
structure Compaction (α : Type) where
  kept : Array α
  holes : Nat
  pending : Compaction.Unread α
  deriving Inhabited

namespace Compaction

def unread (c : Compaction α) := c.pending.toList

@[simp] theorem pending_toArray (c : Compaction α) : c.pending.toArray = c.unread.toArray := rfl

@[simp] theorem pending_size (c : Compaction α) : c.pending.size = c.unread.length :=
  c.pending.size_toList

@[simp] theorem unread_mk (kept : Array α) (holes : Nat) (xs : List α) :
    (Compaction.mk kept holes xs).unread = xs := Unread.toList_ofList xs

@[elab_as_elim] theorem casesUnread {motive : Compaction α → Prop} (c : Compaction α)
    (mk : ∀ kept holes (xs : List α), motive (Compaction.mk kept holes xs)) : motive c := by
  obtain ⟨kept,holes,u⟩ := c
  simpa only [Unread.ofList_toList] using mk kept holes u.toList

theorem as_mk (c : Compaction α) : ∃ (k : Array α) (h : Nat) (xs : List α), c = Compaction.mk k h xs := by
  cases c using casesUnread with | mk k h xs => exact ⟨k,h,xs,rfl⟩

def start (cells : Array α) : Compaction α := ⟨#[], 0, cells.toList⟩

/-- Keep the initialized prefix in place and begin consuming at the checked
    position. The native representation changes only cursor indices. -/
def startAt (cells : Array α) (position : Nat) : Compaction α :=
  ⟨(cells.toList.take position).toArray, 0, cells.toList.drop position⟩

-- Copy the kept prefix once and build the unread spine directly from the suffix.
private def startAtArray (cells : Array α) (position : Nat) : Compaction α :=
  ⟨cells.take position, 0, cells.foldr Unread.cons .empty cells.size position⟩

@[csimp] private theorem startAt_eq_startAtArray : @startAt = @startAtArray := by
  funext α cells position
  unfold startAt startAtArray
  congr 1
  · apply Array.toList_inj.mp
    simp [Array.take, List.extract]
  · unfold Array.foldr
    rw [Array.foldrM_start_stop]
    change Unread.ofList _ = (cells.drop position).foldr _ _
    rw [←Array.foldr_toList]
    simp [Unread.ofList, Array.drop, List.extract, List.take_of_length_le]

def next (c : Compaction α) : Option (α × Compaction α) := do
  let (x, rest) ← c.pending.uncons
  return (x, {c with holes := c.holes+1, pending := rest})

@[simp] theorem next_nil (kept : Array α) (holes : Nat) :
    (Compaction.mk kept holes ([] : List α)).next = none := rfl

@[simp] theorem next_cons (kept : Array α) (holes : Nat) (x : α) (xs : List α) :
    (Compaction.mk kept holes (x :: xs)).next = some (x, Compaction.mk kept (holes+1) xs) := rfl

/-- Taking from the back shortens the unread region. It creates no hole
    between the kept prefix and the unread front. -/
def nextBack (c : Compaction α) : Option (α × Compaction α) := do
  let (x, rest) ← c.pending.unsnoc
  return (x, { c with pending := rest })

@[inline] def keep (c : Compaction α) (x : α) : Option (Compaction α) :=
  if c.holes = 0 then none else some {c with kept := c.kept.push x, holes := c.holes-1}

def contents (c : Compaction α) : List α := c.kept.toList ++ c.unread

def finish (c : Compaction α) : Array α := c.contents.toArray

private def finishArray (c : Compaction α) := c.pending.appendToArray c.kept

@[csimp] private theorem finish_eq_finishArray : @finish = @finishArray := rfl

/-- Transfer the backing vector when no vacancy separates two live regions. -/
def close (c : Compaction α) : Option (Array α) :=
  if c.holes = 0 ∨ c.pending.size = 0 then some c.finish else none

end Compaction
end Vive.Core
