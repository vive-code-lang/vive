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

/-- Keep the initialized prefix in place and begin consuming at the checked
    position. The native representation changes only cursor indices. -/
def startAt (cells : Array α) (position : Nat) : Compaction α :=
  ⟨(cells.toList.take position).toArray, 0, cells.toList.drop position⟩

@[simp] theorem startAt_zero (cells : Array α) : startAt cells 0 = start cells := by
  simp [startAt, start]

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

/-- After a refused close, carry owners until the unread suffix is empty. -/
private def carryUnread (c : Compaction α) : Nat → Option (Array α)
  | 0 => c.close
  | n + 1 => match c.next with
    | none => c.close
    | some (x, advanced) => do
      let kept ← advanced.keep x
      carryUnread kept n

private theorem carryUnread_contents (c : Compaction α) :
    carryUnread c c.unread.length = some c.finish := by
  cases c with
  | mk kept holes unread =>
    induction unread generalizing kept holes with
    | nil => simp [carryUnread, close]
    | cons x xs ih =>
      simp [carryUnread, next, keep, ih, finish, contents, List.append_assoc]

/-- A contiguous cursor closes immediately. A separated cursor carries every
    remaining owner once and then closes. -/
def finishLoop (c : Compaction α) (fuel : Nat) : Option (Array α) :=
  match c.close with
  | some cells => some cells
  | none => carryUnread c fuel

theorem finishLoop_contents (c : Compaction α) :
    finishLoop c c.unread.length = some c.finish := by
  unfold finishLoop
  cases h : c.close with
  | none => exact carryUnread_contents c
  | some xs =>
    unfold close at h
    split at h <;> simp_all

theorem finish_start (xs : Array α) : finish (start xs) = xs := by
  simp [finish, contents, start]

theorem startAt_contents (xs : Array α) (position : Nat) :
    (startAt xs position).contents = xs.toList := by
  simp [contents, startAt]

theorem finish_startAt (xs : Array α) (position : Nat) : finish (startAt xs position) = xs := by
  simp [finish, startAt_contents]

theorem startAt_kept_size (xs : Array α) (position : Nat) (inside : position ≤ xs.size) :
    (startAt xs position).kept.size = position := by
  simp [startAt, Nat.min_eq_left inside]

theorem startAt_next_split (xs : Array α) (before after : List α) (item : α)
    (split : xs.toList = before ++ item :: after) :
    (startAt xs before.length).next = some (item, ⟨before.toArray, 1, after⟩) := by
  simp [startAt, next, split]

theorem finish_removed (before after : List α) :
    (⟨before.toArray, 1, after⟩ : Compaction α).finishLoop after.length =
      some (before ++ after).toArray := by
  simpa [finish, contents] using finishLoop_contents (⟨before.toArray, 1, after⟩ : Compaction α)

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

theorem nextBack_append (kept : Array α) (holes : Nat) (xs : List α) (x : α) :
    (Compaction.mk kept holes (xs ++ [x])).nextBack = some (x, ⟨kept, holes, xs⟩) := by
  simp [nextBack, List.dropLast_append_of_ne_nil]

theorem nextBack_contents (c updated : Compaction α) (x : α)
    (h : c.nextBack = some (x, updated)) :
    updated.contents ++ [x] = c.contents ∧ updated.holes = c.holes := by
  obtain ⟨kept,holes,unread⟩ := c
  cases last : unread.getLast? with
  | none => simp [nextBack, last] at h
  | some y =>
    obtain ⟨xs, rfl⟩ := List.getLast?_eq_some_iff.mp last
    rw [nextBack_append] at h
    cases h
    simp [contents, List.append_assoc]

theorem keep_perm (c updated : Compaction α) (x : α) (h : c.keep x = some updated) :
    updated.contents.Perm (x :: c.contents) := by
  unfold keep at h
  split at h
  · contradiction
  · cases h
    simp [contents]

/-- The cursor never walks beyond the original initialized prefix. -/
def extent (c : Compaction α) : Nat := c.kept.size + c.holes + c.unread.length

theorem startAt_extent (xs : Array α) (position : Nat) : (startAt xs position).extent = xs.size := by
  simp [extent, startAt]
  omega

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
