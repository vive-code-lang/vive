import Vive.Values.Reference.Operations

namespace Vive.Std.SparseDrop

/-- In native destruction the highest physical occupied index is disposed first. -/
def releaseDescending (drop : α → σ → σ) (cells : List (Option α)) (mem : σ) : σ :=
  cells.foldr (fun cell state => cell.elim state (fun x => drop x state)) mem

private theorem empty_release (drop : α → σ → σ) (mem : σ) (cells : List (Option α)) :
    (cells.filterMap id).length = 0 → releaseDescending drop cells mem = mem := by
  induction cells with
  | nil => simp [releaseDescending]
  | cons cell rest ih =>
    cases cell with
    | none =>
      intro h
      simpa [releaseDescending] using ih (by simpa using h)
    | some x => simp

/-- The emitted branch preserves every disposer effect under the live-count
    invariant. No assumption about the values, disposer, order or memory is needed. -/
theorem skip_empty (drop : α → σ → σ) (mem : σ) (cells : List (Option α))
    (counted : live = (cells.filterMap id).length) :
    (if live = 0 then mem else releaseDescending drop cells mem) = releaseDescending drop cells mem := by
  by_cases h : live = 0
  · simpa [h] using (empty_release drop mem cells (counted ▸ h)).symm
  · simp [h]

/-- Specialize the branch to the Reference disposer, which can append owner
    and host-token receipts to memory. Releasing the backing is separate. -/
theorem reference_cells (mem : Vive.Values.Reference.Memory)
    (cells : List (Option Vive.Values.Reference.Value)) (counted : live = (cells.filterMap id).length) :
    (if live = 0 then mem else releaseDescending Vive.Values.Reference.release cells mem) =
      releaseDescending Vive.Values.Reference.release cells mem :=
  skip_empty Vive.Values.Reference.release mem cells counted

#print axioms skip_empty
#print axioms reference_cells
end Vive.Std.SparseDrop
