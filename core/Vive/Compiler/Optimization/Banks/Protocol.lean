-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.Saved

/-! Waiting and completed protocol operations synchronize on the
same held and shared state. A successful receive writes the same word. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference Scheduler
open Interleaving (hit)
variable {p q : Checked} {a b : Context} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy} {s : Slots} {w : World}
variable {pc i j y n : Nat} {held : Standard.Local} {ls rs : Rows} {op : Vive.Std.Operation}

private theorem observed (h : Match env policy a.proc b.proc pc full s ls rs)
    (site : b.proc.code[pc]? = some (.step (.protocol op) y n))
    (edge : (Op.protocol op).canTakeFailure = true ∨ y = n) (data : Provider.Observed b.proc.decl (.protocol op) s ok t) :
    Related env policy a b (state a (if ok then y else n) t held ls w) (state b (if ok then y else n) t held rs w) := by
  have next : (if ok then y else n) ∈ Instr.successors (.step (.protocol op) y n) := by
    rcases edge with edge|rfl
    · cases ok <;> simp [Instr.successors,Instr.edges,edge]
    · cases ok <;> exact .head _
  exact .next (h.keep (h.seen.next site next) data.size (.scheduled site data) rfl rfl)

theorem protocol (h : Match env policy a.proc b.proc pc full s ls rs)
    (before : a.proc.code[pc]? = some (.step (.protocol op) y n))
    (after : b.proc.code[pc]? = some (.step (.protocol op) y n))
    (edge : (Op.protocol op).canTakeFailure = true ∨ y = n) : Move env p q cfg policy i j a b pc s held ls rs w := by
  left
  rw [active_tick,active_tick]
  simp only [Scheduler.active,atFrame,hit before,hit after]
  unfold Scheduler.runProtocol
  cases op <;> simp only [Vive.Std.ProtocolOp.model,pure_bind]
  case' sendWord => cases readArg s _ <;> simp only [bind,Except.bind,pure,Except.pure] <;> try exact .error
  all_goals
    split
    · exact .error
    · exact .next h
    · rename_i ok next shared _
      first
      | exact observed h after edge (.protocol rfl)
      | cases ok
        · exact observed h after edge .refused
        · simp only [↓reduceIte]
          split
          · exact observed h after edge .received
          · exact .error

end Vive.Compiler.Optimization.Banks
