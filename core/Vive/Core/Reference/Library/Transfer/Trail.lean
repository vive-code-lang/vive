-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Caller

/-! The actual ordinary instruction prefix ending at a
    caller checkpoint. A standalone callee that returns
    contributes its complete execution to that prefix,
    including restoration of window parents. -/
namespace Vive.Core.Reference.Library.Transfer

open Machine Provider
open ParallelReturn (withCaller resumeCaller advance_with_caller)

inductive Trail (p : Checked) (policy : RunPolicy) :
    Frame → List Continuation → Memory → Frame → List Continuation → Memory → Prop where
  | here : Trail p policy f ks m f ks m
  | step (ran : advance p policy f ks m = .ok (.next g ps n)) (rest : Trail p policy g ps n k tail end_) :
      Trail p policy f ks m k tail end_

theorem Trail.trans (a : Trail p policy f ks m g ps n) (b : Trail p policy g ps n end_ tail mem) :
    Trail p policy f ks m end_ tail mem := by
  induction a with
  | here => exact b
  | step ran _ ih => exact .step ran (ih b)

theorem Trail.runs (a : Trail p policy f ks m g ps n) :
    Execution p policy oracle f ks m h stop mem k ↔ Execution p policy oracle g ps n h stop mem k := by
  induction a with
  | here => rfl
  | step one _ ih => exact (Execution.after one).trans ih

theorem Trail.returning (ran : exec p policy fuel f ks m = .ok (.returned tag slots,mem))
    (saved : Continuation) (tail : List Continuation) :
    Trail p policy f (ks ++ saved :: tail) m (resumeCaller saved tag slots) tail mem := by
  induction fuel generalizing f ks m with
  | zero => cases ran
  | succ n ih =>
    rw [exec] at ran
    obtain ⟨event,step,rest⟩ := Result.bind_ok ran
    have edge : advance p policy f (ks ++ saved :: tail) m = .ok (withCaller saved tail event) := by
      rw [advance_with_caller,step]; rfl
    cases event with
    | stop _ _ => cases rest; exact .step edge .here
    | next _ _ _ => exact .step edge (ih rest)

end Vive.Core.Reference.Library.Transfer
