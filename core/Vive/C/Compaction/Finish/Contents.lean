-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Transfers

/-! The full physical image is determined by the incoming cursor. For a
cell in the moved interval, the source is its original neighbor at an
offset equal to the gap size. Every other cell keeps its old contents. -/
namespace Vive.C.Compaction.Cursor
variable {s : Cursor α}

def gap (s : Cursor α) := s.read - s.kept

def compacted (s : Cursor α) : Buffer α := {s.close with
  data := fun i => if s.kept ≤ i ∧ i < s.close.len then s.storage.data (i + s.gap) else s.storage.data i}

theorem compacted_adjacent (h : s.kept = s.read ∨ s.read = s.storage.len) (le : s.kept ≤ s.read) :
    s.compacted = s.close := by
  suffices ht : s.compacted.data = s.storage.data by
    change {s.close with data := s.compacted.data} = s.close
    rw [ht]; rfl
  funext i
  rcases h with contiguous | exhausted
  · simp [compacted,gap,contiguous]
  · have end_ : s.close.len = s.kept := by unfold close; dsimp; omega
    simp [compacted,end_,show ¬ (s.kept ≤ i ∧ i < s.kept) by omega]

theorem compacted_advance (lt : s.read < s.storage.len) (le : s.kept ≤ s.read) (cell : s.storage.data s.read = some x) :
    (s.advance.keep x).compacted = s.compacted := by
  have same : (s.advance.keep x).gap = s.gap := by simp [gap,advance,keep]
  have len : (s.advance.keep x).close.len = s.close.len := by simp [advance,keep,close]
  have inside : s.kept < s.close.len := by simp only [close]; omega
  have payload : (s.advance.keep x).compacted.data = s.compacted.data := by
    funext i
    simp only [compacted,same,len]
    simp only [advance,keep,Cells.write]
    by_cases start : i = s.kept
    · subst i
      have dest : s.kept + s.gap = s.read := by unfold gap; omega
      simp [inside,dest,cell]
    · by_cases next : s.kept ≤ i ∧ i < s.close.len
      · have more : s.kept+1 ≤ i := by omega
        have distinct : s.kept ≠ i + s.gap := by omega
        simp [next.1,next.2,more,distinct]
      · simp [next,show ¬(s.kept+1 ≤ i ∧ i < s.close.len) by omega,Ne.symm start]
  change {s.compacted with data := (s.advance.keep x).compacted.data, len := (s.advance.keep x).close.len} = s.compacted
  rw [payload,len]; rfl

theorem Models.compacted (h : s.Models cap c) : s.compacted.Models cap c.finish := by
  obtain ⟨k,n,xs,rfl⟩ := c.as_mk
  induction xs generalizing k s with
  | nil =>
    have closed : (Core.Compaction.mk k n ([] : List α)).close = some (Core.Compaction.mk k n ([] : List α)).finish := by
      simp [Core.Compaction.close]
    obtain ⟨test,post⟩ := h.close closed
    rw [compacted_adjacent test h.order.1]
    exact post
  | cons x xs ih =>
    obtain ⟨lt,cell,mid⟩ := h.next (Core.Compaction.next_cons k n x xs)
    have save : (Core.Compaction.mk k (n+1) xs).keep x = some ⟨k.push x,n,xs⟩ := by simp [Core.Compaction.keep]
    have tail := ih (k.push x) (mid.keep save).2
    rw [compacted_advance lt h.order.1 cell] at tail
    simpa [Core.Compaction.finish,Core.Compaction.contents,List.append_assoc] using tail

end Vive.C.Compaction.Cursor
