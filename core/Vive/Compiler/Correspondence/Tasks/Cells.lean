-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Operations

namespace Vive.Compiler.Correspondence.Tasks
open Core Reference

abbrev Cells (α : Type) := Array (Option α)

/-- A named symbolic cell records the exact content of its slot,
    including vacancy when the named operand is empty. -/
structure Tracks (eval : α → Option Reference.Value) (row : Cells α) (slots : Slots) : Prop where
  size : row.size = slots.size
  cell : ∀ (i : Nat) x, row[i]?.join = some x → slots[i]? = some (eval x)

variable {α : Type} {eval : α → Option Reference.Value}

theorem Tracks.empty (n : slots.size = argc) : Tracks eval (Array.replicate argc none) slots := by
  constructor
  · simpa using n.symm
  · intro i x h
    by_cases lt : i < argc <;> simp [lt] at h

theorem Tracks.put (h : Tracks eval row slots) (i : Nat) (x : α) :
    Tracks eval (row.set! i (some x)) (slots.set! i (eval x)) := by
  refine ⟨by simp [h.size],fun j y hit => ?_⟩
  simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,h.size] at hit ⊢
  split at hit <;> rename_i change_
  · simp [change_] at hit ⊢
    split at hit <;> simp_all
  · simp [change_,h.cell j y hit]

/-- Record the result slots copied by the machine's call restoration. -/
def record (row : Cells α) (args : List Nat) (label_ : Nat → α) :=
  args.zipIdx.foldl (fun r (pos,j) => r.set! pos (some (label_ j))) row

theorem Tracks.recorded (h : Tracks eval row slots) (label_ : Nat → α) (same : ∀ j, eval (label_ j) = returned[j]!) :
    Tracks eval (record row args label_) (restoreArgs slots args returned) := by
  unfold record restoreArgs
  generalize args.zipIdx = xs
  induction xs generalizing row slots with
  | nil => exact h
  | cons head xs ih =>
    obtain ⟨i,j⟩ := head
    have next := h.put i (label_ j)
    rw [same] at next
    exact ih next

end Vive.Compiler.Correspondence.Tasks
