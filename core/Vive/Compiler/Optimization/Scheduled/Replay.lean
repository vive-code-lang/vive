-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Scheduled.Replay.Trace
import Vive.Core.Reference.Interleaving.Runnable.Certificate

/-! Transfer a prepared execution to the original scheduler, including
the public slots, memory, protocol state and bank identities. -/
namespace Vive.Compiler.Optimization.Scheduled
open Core Reference
open Interleaving
open Interleaving.Schedule (run)
open FrameOccupancy.Composition (Inputs)
variable {args : Slots} {p q : Checked} {cfg : Runtime.Service.RunOptions} {policy : RunPolicy}

private theorem grants (h : Body p names a b) : Runnable.grants a = Runnable.grants b := by
  simp only [Runnable.grants,h.layout.1.2.2.2.1]

/-- Every prepared schedule that completes has a schedule in the
linked graph with matching public data, held capabilities and final
world. This uses the same initial memory, policy and options. -/
theorem Certificate.transport (c : Certificate p q name mode_) (typed : Inputs p.records c.worker.before.decl args)
    (target : run q cfg policy (Runnable.boot c.worker.after args m).1 (Runnable.boot c.worker.after args m).2 turns =
      .ok (.returned stop held rs,w)) :
    ∃ trace before ls, turns.length ≤ trace.length ∧ trace.length ≤ 3*turns.length ∧
      run p cfg policy (Runnable.boot c.worker.before args m).1 (Runnable.boot c.worker.before args m).2 trace =
        .ok (.returned before held ls,w) ∧
      observed c.worker.before.decl.args.length before = observed c.worker.after.decl.args.length stop ∧ Banks.keys ls = Banks.keys rs := by
  let a := c.worker.before
  let b := c.worker.after
  let lhs := Runnable.boot a args m
  let rhs := Runnable.boot b args m
  have start : Replay.Sync p policy c.names a.decl.args.length (some lhs) (some rhs) := by
    unfold lhs rhs Runnable.boot
    rw [←grants c.worker.body]
    exact Replay.sync (c.initial typed)
  obtain ⟨x,eq,both⟩ := start.expose
  have old : lhs = (x,rhs.2) := Option.some.inj eq
  have ready : Support p policy c.names (some lhs) := Support.initial c.supported c.worker.source typed
  rw [eq] at ready
  obtain ⟨trace,out,lo,hi,source,tree⟩ := both.follows c.linked ready target
  obtain ⟨before,ls,rfl,slots,rows⟩ := tree.returned
  refine ⟨trace,before,ls,lo,hi,?_,?_,rows⟩
  · change run _ _ _ lhs.1 lhs.2 _ = _
    rw [old]
    exact source
  · simpa only [←c.worker.body.layout.1.1] using slots

end Vive.Compiler.Optimization.Scheduled
