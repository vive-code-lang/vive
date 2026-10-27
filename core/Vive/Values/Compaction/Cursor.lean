import Std

/-! Cursor state and operations used by reference execution. -/
namespace Vive.Values

/-- The kept prefix and unread suffix own all live elements of a compaction
    cursor. Consuming a suffix element opens one slot for a later keep. -/
structure Compaction (α : Type) where
  kept : Array α
  holes : Nat
  unread : List α
  deriving Inhabited

namespace Compaction

def start (cells : Array α) : Compaction α := ⟨#[], 0, cells.toList⟩

/-- Keep the initialized prefix in place and begin consuming at the checked
    position. The native representation changes only cursor indices. -/
def startAt (cells : Array α) (position : Nat) : Compaction α :=
  ⟨(cells.toList.take position).toArray, 0, cells.toList.drop position⟩

def next (c : Compaction α) : Option (α × Compaction α) := match c.unread with
  | [] => none
  | x :: xs => some (x, {c with holes := c.holes+1, unread := xs})

/-- Taking from the back shortens the unread region. It creates no hole
    between the kept prefix and the unread front. -/
def nextBack (c : Compaction α) : Option (α × Compaction α) := do
  let x ← c.unread.getLast?
  return (x, { c with unread := c.unread.dropLast })

def keep (c : Compaction α) (x : α) : Option (Compaction α) :=
  if c.holes = 0 then none else some {c with kept := c.kept.push x, holes := c.holes-1}

def contents (c : Compaction α) : List α := c.kept.toList ++ c.unread

def finish (c : Compaction α) : Array α := c.contents.toArray

/-- Transfer the backing vector when no vacancy separates two live regions. -/
def close (c : Compaction α) : Option (Array α) :=
  if c.holes = 0 ∨ c.unread.isEmpty then some c.finish else none

end Compaction
end Vive.Values
