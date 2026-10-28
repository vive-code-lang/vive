import Vive.Values.Compaction.Cursor

open Vive.Values

namespace HeapDrain

theorem whole (xs : List α) :
    Compaction.startAt xs.toArray 0 = Compaction.mk #[] 0 xs := by
  simp [Compaction.startAt]

theorem take_front (x : α) (xs : List α) (holes : Nat) :
    (Compaction.mk #[] holes (x :: xs)).next =
      some (x, Compaction.mk #[] (holes + 1) xs) := by
  simp

theorem take_back (xs : List α) (x : α) (holes : Nat) :
    (Compaction.mk #[] holes (xs ++ [x])).nextBack =
      some (x, Compaction.mk #[] holes xs) := by
  simp [Compaction.nextBack, List.getLast?_concat, List.dropLast_concat]

theorem finish_exhausted (holes : Nat) :
    let cursor : Compaction α := ⟨#[], holes, ([] : List α)⟩
    cursor.next = none ∧ cursor.nextBack = none ∧ cursor.close = some #[] := by
  simp [Compaction.nextBack, Compaction.close, Compaction.finish, Compaction.contents]

end HeapDrain
