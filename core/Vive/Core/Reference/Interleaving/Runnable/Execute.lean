-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Runnable.Certificate

/-! The executable reference runner checks its fuel after checking for
    a terminal result. Its only diagnostic on a runnable graph is fuel
    exhaustion; declared faults are returned terminal results. -/
namespace Vive.Core.Reference.Interleaving.Runnable

/-- The only possible error from the executable loop is its explicit
    fuel diagnostic. Protocol waits may consume the entire budget. -/
theorem Progress.execute (ready : Progress p cfg policy q args memory Hosted.closed () (fun _ _ => true))
    (failed : Scheduler.execute p q args (grants q) cfg policy fuel memory = .error reason) :
    reason = s!"execution has not returned after {fuel} steps" := by
  obtain ⟨t,v,ran⟩ := Throughout.stock ready (List.range fuel)
  unfold boot at ran
  rw [Schedule.execute_eq] at failed
  dsimp only at failed
  rw [ran] at failed
  cases t <;> cases failed <;> rfl

end Vive.Core.Reference.Interleaving.Runnable
