-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Workers.Step

/-! The complete serial semantics of task_workers. The induction
    follows the bounded split itself, so the same result applies
    for an admitted launch and for its one-lane fallback. -/
namespace Vive.Core.Reference.Library.TaskGroup.Workers

open Claim (Request)
open Dialogue (Env visible)
open Provider (Oracle Execution)
open Lane (ReturnsAs)
variable {oracle : Oracle σ} {load : σ → Store} {s : Scope} {r : Request}
  (l : Linked source p q) (self_ : p.findProc? q.decl.name = some q)

include self_

theorem Linked.dispatch (count : UInt64) : Dispatch l oracle load count := by
  intro s r flag h stop mem k ports ty valid ready run
  let e := Env.initial (seed s r.pool count) r.memory r.policy
  have first : First s r.pool count 0 e := rfl
  have g := l.split ports ty valid first rfl rfl ready (fun n _ => Linked.dispatch n)
  have returned : Dialogue.Returned p oracle q (inputs 0) e h (visible q.decl.args.length stop) mem k := by
    refine ⟨stop,?_,rfl⟩
    rw [first.inputs]
    exact (l.call self_).mp run
  obtain ⟨tag,post⟩ := g.holds ((Dialogue.dialogue_sound l.body.body g.supplied).mp returned)
  rw [l.body.arity] at tag
  exact ⟨SharedCell.reveal tag,post⟩
termination_by count.toNat

theorem Linked.history (ports : Ports p oracle load s.id.queue s.element)
    (ty : l.element = s.element) (valid : l.valid r) (state : s.ready load r.original c h)
    (run : Execution p r.policy oracle (Machine.frame q (actual s r.pool count)) [] r.memory h stop mem k) :
    ReturnsAs stop true (actual s r.pool count) ∧ Completed s load l.act r c mem k :=
  l.dispatch self_ count ports ty valid state ((l.call self_).mpr run)

end Vive.Core.Reference.Library.TaskGroup.Workers
