-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Prefix

/-! A finite stretch of ordinary transitions. An inlined call can
remove its activation and return from a trace while preserving each
provider observation and its position relative to other calls. -/

namespace Vive.Compiler.Optimization
open Core Reference Reference.Machine

inductive Segment (p : Checked) (policy : RunPolicy) :
    Frame → List Continuation → Memory → Frame → List Continuation → Memory → Prop where
  | nil : Segment p policy f ks m f ks m
  | cons (step : advance p policy f ks m = .ok (.next g ls n))
      (rest : Segment p policy g ls n h stack k) : Segment p policy f ks m h stack k

theorem Segment.append (a : Segment p policy f ks m g ls n) (b : Segment p policy g ls n h stack k) :
    Segment p policy f ks m h stack k := by
  induction a with
  | nil => exact b
  | cons step _ ih => exact .cons step (ih b)

theorem Segment.follow (steps : Segment p policy f ks m g ls n)
    (prior : Provider.Prefix p policy oracle proc args start initial f ks m host) :
    Provider.Prefix p policy oracle proc args start initial g ls n host := by
  induction steps with
  | nil => exact prior
  | cons step _ ih => exact ih (prior.next (.ordinary step))

theorem Segment.prepend (steps : Segment p policy f ks m g ls n)
    (run : Provider.Execution p policy oracle g ls n host out final state) :
    Provider.Execution p policy oracle f ks m host out final state := by
  induction steps with
  | nil => exact run
  | cons step _ ih => exact .next (.ordinary step) (ih run)

theorem deterministic (replay : advance p policy f ks m = .ok next)
    (step : Provider.Step p policy oracle f ks m host after state) : after = next ∧ state = host := by
  cases step with
  | ordinary run => exact ⟨Except.ok.inj (run.symm.trans replay),rfl⟩
  | foreign call => exact (call.no_ordinary policy next replay).elim

end Vive.Compiler.Optimization
