import Vive.Values.Reference.Operations

namespace Vive.Std.HeapRetain
open Vive.Values Vive.Values.Reference

/-- The retain predicate receives the original resident through a shared buffer loan. -/
theorem original_probe (xs : Array Value) (pos : UInt64) (resident : xs[pos.toNat]? = some v) :
    runOp policy #[some (.reference (.buffer cap xs)), none] mem (.borrowCell 1 0 (.lit pos)) =
      .ok ⟨true, #[some (.reference (.buffer cap xs)), some (.reference v)], mem⟩ := by
  simp [runOp, liveAt, readArg, resident, bind, Except.bind, pure, Except.pure]

/-- Swapping the rejected resident to the tail makes that same value available to take. -/
theorem removed_at_tail (xs : Array α) (pos tail : Nat) (hp : pos < xs.size)
    (ht : tail < xs.size) (step : IndexedBuffer.swap xs pos tail = some ys) :
    ys[tail]? = some xs[pos] := by
  simp [IndexedBuffer.swap, hp, ht] at step
  subst ys
  rw [getElem?_pos _ _ (by simpa using ht)]
  exact congrArg some (Array.getElem_swap_right (xs := xs))

/-- Every unread slot precedes both indices, so it survives swap and pop unchanged. -/
theorem unread_prefix (xs : Array α) (i pos : Nat) (unread : i < pos) (hp : pos < xs.size)
    (step : IndexedBuffer.swap xs pos (xs.size - 1) = some ys) :
    ys.pop[i]? = xs[i]? := by
  have tail : xs.size - 1 < xs.size := by omega
  simp [IndexedBuffer.swap, hp, tail] at step
  subst ys
  rw [getElem?_pos _ _ (by simp; omega), getElem?_pos _ _ (by omega)]
  simp only [Option.some.injEq, Array.getElem_pop]
  exact Array.getElem_swap_of_ne (Nat.lt_trans unread hp) (Nat.ne_of_lt unread) (by omega)

#print axioms original_probe
#print axioms removed_at_tail
#print axioms unread_prefix
end Vive.Std.HeapRetain
