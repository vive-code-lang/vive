-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler
import Vive.Compiler.Optimization.Scheduled.Step

/-! Compare prepared workers in the actual scheduler with a
projection of intermediate slots. Capture each owner cell and its
resolved value before later writes can replace its original carrier. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference
open Banks (result Completes)
variable {p q : Checked} {policy : RunPolicy} {cfg : Runtime.Service.RunOptions} {args : Slots}
variable {grants : Runtime.Service.Grants} {mem : Memory} (c : Certificate p q root)
variable (inputs : FrameOccupancy.Composition.Inputs p.records c.worker.before.decl args)
include inputs

/-- The location mask can hide different slots while the procedure runs.
Each completed execution exposes its exact slots and bank observations. -/
theorem Certificate.clock (fuel : Nat) :
    (Scheduler.execute p c.worker.before args grants cfg policy fuel mem).toOption.map result =
      (Scheduler.execute q c.worker.after args grants cfg policy fuel mem).toOption.map result := by
  simp only [Banks.finished]
  exact ((c.initial inputs).walk c.mode c.linked (Support.initial c.supported c.worker.source inputs) fuel).result

omit inputs in
private theorem completes_iff :
    Completes p a args grants cfg policy mem result out ↔
      ∃ n, (Scheduler.execute p a args grants cfg policy n mem).toOption.map result = some out := by
  have ok (x : Core.Result Scheduler.Outcome) (v) : x.toOption = some v ↔ x = .ok v := by
    cases x <;> simp [Except.toOption]
  simp [Completes,Option.map_eq_some,ok]

/-- Equality of completed results under both selected schedulers. -/
theorem Certificate.run :
    Completes p c.worker.before args grants cfg policy mem result out ↔
      Completes q c.worker.after args grants cfg policy mem result out := by
  simp only [completes_iff,c.clock inputs]

/-- The callable wrapper extracts the same data at each budget after
both graphs pass their grant checks. -/
theorem Certificate.callable (source : Capabilities.checkCallable p = .ok ()) (target : Capabilities.checkCallable q = .ok ()) (fuel : Nat) :
    (Scheduler.callable p c.worker.before args policy fuel mem).toOption =
      (Scheduler.callable q c.worker.after args policy fuel mem).toOption := by
  rw [Banks.callable_scheduled c.original source,Banks.callable_scheduled c.prepared target]
  simp only [Banks.grantsFor,c.worker.body.layout.1.2.2.2.1,Banks.finished]
  have agree {x y} (pair : Paired p policy c.names c.worker.before.decl.args.length x y) : Banks.observe Banks.data x = Banks.observe Banks.data y := by
    cases pair <;> rfl
  exact agree ((c.initial inputs).walk c.mode c.linked (Support.initial c.supported c.worker.source inputs) fuel)

end Vive.Compiler.Optimization.Scheduled
