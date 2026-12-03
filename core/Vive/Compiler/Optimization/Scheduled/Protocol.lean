-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.State

/-! A protocol step may read a visible input and publish a received word.
Both task trees retain the corresponding private frame projection. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference Scheduler
open Banks (Context state tick Rows keys)
open Interleaving (hit)
variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy}
variable {i pc y n d : Nat} {s t : Slots} {ls rs : Rows} {held : Standard.Local} {w : World} {op : Vive.Std.Operation}

private theorem response (path : Chain p policy names total a b) (live : Live p policy a.proc b.proc pc s t ls rs)
    (before : a.proc.code[pc]? = some (.step (.protocol op) y n)) (after : b.proc.code[pc]? = some (.step (.protocol op) y n))
    (edge : (Op.protocol op).canTakeFailure = true ∨ y = n) (next : Covered (positions p a.proc b.proc pc) (positions p a.proc b.proc) y n)
    (action : Provider.Observed a.proc.decl (.protocol op) s ok u)
    (after_ : Agree (positions p a.proc b.proc pc) u v) :
    Paired p policy names total (state a (if ok then y else n) u held ls w) (state b (if ok then y else n) v held rs w) := by
  have go : (if ok then y else n) ∈ Instr.successors (.step (.protocol op) y n) := by
    rcases edge with edge|rfl
    · cases ok <;> simp [Instr.successors,Instr.edges,edge]
    · cases ok <;> exact .head _
  exact .next path (live.keep (live.past.scheduled before action) (live.here.next after go) (after_.widen (next.taken ok)) rfl rfl)

theorem protocol (path : Chain p policy names total a b) (live : Live p policy a.proc b.proc pc s t ls rs)
    (before : a.proc.code[pc]? = some (.step (.protocol op) y n)) (after : b.proc.code[pc]? = some (.step (.protocol op) y n))
    (edge : (Op.protocol op).canTakeFailure = true ∨ y = n) (visible : sends (positions p a.proc b.proc pc) op)
    (next : Covered (positions p a.proc b.proc pc) (positions p a.proc b.proc) y n) :
    Moves p q names total cfg policy i a b pc s t held ls rs w := by
  unfold Moves
  rw [Banks.active_tick,Banks.active_tick]
  simp only [Scheduler.active,Banks.atFrame,hit before,hit after]
  unfold Scheduler.runProtocol
  cases op <;> simp only [Vive.Std.ProtocolOp.model,pure_bind]
  case' sendWord block index =>
    have same : readArg s (.reg index) = readArg t (.reg index) := live.agree.word visible
    rw [same]
    cases readArg t (.reg index) <;> simp only [bind,Except.bind,pure,Except.pure] <;> try exact .error
  all_goals
    split
    · exact .error
    · exact .next path live
    · rename_i ok _ _ _
      first
      | exact response path live before after edge next (.protocol rfl) live.agree
      | cases ok
        · exact response path live before after edge next .refused live.agree
        · simp only [↓reduceIte]
          split
          · exact response path live before after edge next .received (installed live.agree)
          · exact .error

end Vive.Compiler.Optimization.Scheduled
