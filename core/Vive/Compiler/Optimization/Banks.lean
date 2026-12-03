-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Dispatch

/-! Check native saved-word optimizations using the scheduled Core
interpreter. Its step performs both bank effects and ordinary data
operations, yielding an executable cross-graph comparison. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : CheckedProc} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n k d : Nat} {held : Standard.Local} {ls rs : Rows} {flag : Bool} {x : Arg}
variable {full : Bool}

/-- Each prepared budget corresponds to a source budget with at most
one extra tick per reached block. The observer includes the complete
slot array and each bank's receipt, epoch and saved-word stack. -/
theorem Certificate.budgets (c : Certificate p q name) (arity : args.size = c.before.decl.args.length)
    (fuel : Nat) : ∃ n, fuel ≤ n ∧ n ≤ 2*fuel ∧
      (Scheduler.execute p c.before args grants cfg policy n mem).toOption.map result =
      (Scheduler.execute q c.after args grants cfg policy fuel mem).toOption.map result :=
  Banks.budgets (tracks c.accepted) (start c.accepted arity) Related.result fuel

/-- Equality of the sets of completed results under the same grants,
choices, policy and initial memory in the executable scheduler. -/
theorem Certificate.run (c : Certificate p q name) (arity : args.size = c.before.decl.args.length) :
    Completes p c.before args grants cfg policy mem result out ↔ Completes q c.after args grants cfg policy mem result out :=
  completion (tracks c.accepted) (start c.accepted arity) Related.result

end Vive.Compiler.Optimization.Banks
