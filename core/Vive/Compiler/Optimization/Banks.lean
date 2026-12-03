-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Dispatch

/-! Check native saved-word optimizations using the scheduled Core
interpreter. Its step performs both bank effects and ordinary data
operations, yielding an executable cross-graph comparison. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler

/-- Each prepared budget corresponds to a source budget with at most
one extra tick per reached block. The observer includes the complete
slot array and each bank's receipt, epoch and saved-word stack. -/
theorem Certificate.budgets (c : Certificate p q name) (arity : args.size = c.before.decl.args.length)
    (fuel : Nat) : ∃ n, fuel ≤ n ∧ n ≤ 2*fuel ∧
      (Scheduler.execute p c.before args grants cfg policy n mem).toOption.map result =
      (Scheduler.execute q c.after args grants cfg policy fuel mem).toOption.map result :=
  Banks.budgets (tracks c.linked) (c.initial arity) Whole.result fuel

/-- A tree containing forks compares at exactly the same public budget. -/
theorem Certificate.clock (c : Certificate p q name) (arity : args.size = c.before.decl.args.length)
    (same : c.methods.fixed) (fuel : Nat) :
    (Scheduler.execute p c.before args grants cfg policy fuel mem).toOption.map result =
      (Scheduler.execute q c.after args grants cfg policy fuel mem).toOption.map result := by
  obtain ⟨n,_,_,paired⟩ := follows (cfg := cfg) (policy := policy) (tracks c.linked)
    (c.initial (prior := grants) (mem := mem) arity) fuel
  have h := paired.1 same
  have e : n = fuel := by omega
  subst n
  simpa only [finished] using paired.result

open Interleaving.Schedule in
def timed (p : Checked) (root : CheckedProc) (args : Slots) (grants : Runtime.Service.Grants)
    (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (mem : Memory) (ticks : List Nat) :=
  let (t,w) := boot root args grants mem 17
  observe result (run p cfg policy t w ticks).toOption

/-- Every finite sequence of scheduler choices gives matching results,
including sequences different from the public interpreter's clock. -/
theorem Certificate.interleaving (c : Certificate p q name) (arity : args.size = c.before.decl.args.length)
    (fixed : c.methods.fixed) (ticks : List Nat) :
    timed p c.before args grants cfg policy mem ticks = timed q c.after args grants cfg policy mem ticks := by
  unfold timed
  have pair := (c.initial (policy := policy) (prior := grants) (mem := mem) arity).2
  generalize boot c.before args grants mem 17 = x at pair ⊢
  generalize boot c.after args grants mem 17 = y at pair ⊢
  cases pair with
  | tree both =>
    exact Whole.result (i := 0) (j := 0) ⟨fun _ => rfl,both.runTogether fixed c.linked ticks⟩

/-- Equality of the sets of completed results under the same grants,
choices, policy and initial memory in the executable scheduler. -/
theorem Certificate.run (c : Certificate p q name) (arity : args.size = c.before.decl.args.length) :
    Completes p c.before args grants cfg policy mem result out ↔ Completes q c.after args grants cfg policy mem result out :=
  completion (tracks c.linked) (c.initial arity) Whole.result

end Vive.Compiler.Optimization.Banks
