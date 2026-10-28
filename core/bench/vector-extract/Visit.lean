import Vive.Values.Compaction

namespace Vive.Std.VectorExtract
open Vive.Values

/-- A caller can put any owned replacement into the vacancy obtained by next.
    The retry edge in vector_retain_refill cannot run for an authentic visit. -/
theorem refill_after_visit (before after : Compaction α) (original replacement : α)
    (visit : before.next = some (original, after)) :
    ∃ restored, after.keep replacement = some restored ∧
      restored.contents = before.kept.toList ++ replacement :: after.unread ∧
      restored.holes = before.holes := by
  cases before using Compaction.casesUnread with
  | mk kept holes unread =>
    cases unread with
    | nil => simp [Compaction.next] at visit
    | cons x xs =>
      simp [Compaction.next] at visit
      obtain ⟨rfl, rfl⟩ := visit
      refine ⟨⟨kept.push replacement, holes, xs⟩, ?_, ?_, rfl⟩
      · simp [Compaction.keep]
      · simp [Compaction.contents, List.append_assoc]

/-- Omitting a visited owner leaves the prior prefix and the exact unvisited suffix. -/
theorem finish_after_omit (before after : Compaction α) (original : α)
    (visit : before.next = some (original, after)) :
    after.finishLoop after.unread.length = some ((before.kept.toList ++ after.unread).toArray) := by
  rw [Compaction.finishLoop_contents]
  cases before using Compaction.casesUnread with
  | mk kept holes unread =>
    cases unread with
    | nil => simp [Compaction.next] at visit
    | cons x xs =>
      simp [Compaction.next] at visit
      obtain ⟨rfl, rfl⟩ := visit
      rfl

/-- Closing before the first selected visit returns the original full vector. -/
theorem finish_unvisited_range (cells : Array α) (first : Nat) :
    let c := Compaction.startAt cells first
    c.finishLoop c.unread.length = some cells := by
  simp [Compaction.finishLoop_contents, Compaction.finish_startAt]

#print axioms refill_after_visit
#print axioms finish_after_omit
#print axioms finish_unvisited_range
end Vive.Std.VectorExtract
