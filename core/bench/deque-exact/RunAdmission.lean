import Vive.Values.IndexedBuffer
import Init.Omega

namespace Vive.Std.DequeExact
open Vive.Values

/-- The low run fits in the vacant extension; its whole source is occupied. -/
theorem low_run {cells : Array (Option α)} (size : cells.size = next)
    (fits : prefix ≤ cap ∧ cap + prefix ≤ next)
    (live : ∀ i, i < prefix → cells[i]!.isSome = true)
    (fresh : ∀ j, cap ≤ j → j < next → cells[j]!.isNone = true) :
    (IndexedBuffer.moveWithin cells 0 prefix cap).isSome = true := by
  apply IndexedBuffer.moveWithin_admitted
  · omega
  · intro i hi; simpa using live i (by omega)
  · intro i hi; right; exact fresh _ (by omega) (by omega)

/-- Destinations still below the old end belong to this same occupied suffix.
    Every other destination is a vacant slot in the new extension. -/
theorem high_run {cells : Array (Option α)} (size : cells.size = next)
    (valid : head < cap) (growth : cap < next)
    (live : ∀ j, head ≤ j → j < cap → cells[j]!.isSome = true)
    (fresh : ∀ j, cap ≤ j → j < next → cells[j]!.isNone = true) :
    (IndexedBuffer.moveWithin cells head cap (head + (next - cap))).isSome = true := by
  apply IndexedBuffer.moveWithin_admitted
  · omega
  · intro i hi; exact live _ (by omega) (by omega)
  · intro i hi
    by_cases old : head + (next - cap) + i < cap
    · left; exact ⟨by omega,old⟩
    · right; exact fresh _ (by omega) (by omega)

#print axioms low_run
#print axioms high_run
end Vive.Std.DequeExact
