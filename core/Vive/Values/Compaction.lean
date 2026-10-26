import Std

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

def next (c : Compaction α) : Option (α × Compaction α) := match c.unread with
  | [] => none
  | x :: xs => some (x, {c with holes := c.holes+1, unread := xs})

def keep (c : Compaction α) (x : α) : Option (Compaction α) :=
  if c.holes = 0 then none else some {c with kept := c.kept.push x, holes := c.holes-1}

def contents (c : Compaction α) : List α := c.kept.toList ++ c.unread

def finish (c : Compaction α) : Array α := c.contents.toArray

theorem finish_start (xs : Array α) : finish (start xs) = xs := by
  simp [finish, contents, start]

theorem next_perm (c updated : Compaction α) (x : α) (h : c.next = some (x, updated)) :
    (x :: updated.contents).Perm c.contents := by
  cases c with
  | mk kept holes unread =>
    cases unread with
    | nil => simp [next] at h
    | cons y ys =>
      simp [next] at h
      obtain ⟨rfl, rfl⟩ := h
      exact (List.perm_middle (a := y) (l₁ := kept.toList) (l₂ := ys)).symm

theorem keep_perm (c updated : Compaction α) (x : α) (h : c.keep x = some updated) :
    updated.contents.Perm (x :: c.contents) := by
  unfold keep at h
  split at h
  · contradiction
  · cases h
    simp [contents]

/-- The cursor never walks beyond the original initialized prefix. -/
def extent (c : Compaction α) : Nat := c.kept.size + c.holes + c.unread.length

theorem next_extent (c updated : Compaction α) (x : α) (h : c.next = some (x, updated)) :
    updated.extent = c.extent := by
  cases c with
  | mk kept holes unread =>
    cases unread with
    | nil => simp [next] at h
    | cons y ys =>
      simp [next] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [extent, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem keep_extent (c updated : Compaction α) (x : α) (h : c.keep x = some updated) :
    updated.extent = c.extent := by
  unfold keep at h
  split at h
  · contradiction
  · cases h
    simp [extent]
    omega

end Compaction
end Vive.Values
