-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Account
import Vive.Compiler.Correspondence.Tasks.History.Answers
import Vive.Compiler.Correspondence.Tasks.History.Record

/-! S-TASK-002. Every ordinary completion of a certified lexical
    window scope has a source-level account in the same concrete
    scheduler history. A worker's projected visits keep their
    original order, path, input and output worlds. Individual
    launch decisions can differ, and already running siblings
    finish when a later launch is denied. -/
namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference
open Interleaving.Execution (start)
open Prefix (Values Provided)

variable {launch : Prefix.Certificate source p entry} {v : Values} {finish : Returned}

theorem scheduled (cert : Observe.Certificate launch)
    (args : Provided v launch.body.proc launch.plan.inputs launch.plan.root slots) (size : v.base.length < UInt64.size)
    (ran : Interleaving.Schedule.run p cfg policy (start launch.body.proc slots banks) w ticks = .ok (finish.task,next)) :
    ∃ log, Recorded (Scheduling.stock p cfg policy) id (start launch.body.proc slots banks) w ticks log finish.task next ∧
      Account cert v log finish := by
  obtain ⟨log,history⟩ := stock_log ran
  exact ⟨log,history,account cert args size history.stock.part⟩

/-- The same account holds when a driver supplies native replies
    and chooses admission at each scheduled launch. -/
theorem hosted_run (cert : Observe.Certificate launch)
    (args : Provided v launch.body.proc launch.plan.inputs launch.plan.root slots) (size : v.base.length < UInt64.size)
    (ran : Interleaving.Hosted.run driver p cfg policy (start launch.body.proc slots banks) w ticks admission =
      .ok (finish.task,next)) :
    ∃ log, Recorded (Scheduling.driven driver p cfg policy admission) Prod.fst (start launch.body.proc slots banks)
      w ticks log finish.task next ∧ Account cert v log finish := by
  obtain ⟨log,history⟩ := hosted_log ran
  exact ⟨log,history,account cert args size history.hosted.part⟩

abbrev grants (q : CheckedProc) := Runtime.Service.Grants.ofEntry q.decl.capabilities.entry.model

/-- Recover the account from the built-in scheduled executor's
    receipt. Its memory and protocols agree with the final world
    of the recorded run from its actual boot state. -/
theorem executed (cert : Observe.Certificate launch)
    (args : Provided v launch.body.proc launch.plan.inputs launch.plan.root slots) (size : v.base.length < UInt64.size)
    (ran : Scheduler.execute p launch.body.proc slots (grants launch.body.proc) cfg policy fuel mem = .ok receipt)
    (ordinary : receipt.stop = .returned tag outputs) :
    let initial := Scheduler.boot launch.body.proc slots (grants launch.body.proc) mem 17
    ∃ count ≤ fuel, ∃ log banks world, let done := Returned.mk tag outputs receipt.held banks
      Recorded (Scheduling.stock p cfg policy) id initial.1 initial.2 (List.range count) log done.task world ∧
        world.memory = receipt.memory ∧ world.protocols = receipt.protocols ∧ Account cert v log done := by
  obtain ⟨n,bound,bs,world,run,memory,protocols⟩ := Interleaving.Schedule.executed_prefix ran
  rw [ordinary] at run
  obtain ⟨log,h,claim⟩ := scheduled (finish := ⟨tag,outputs,receipt.held,bs⟩) cert args size run
  exact ⟨n,bound,log,bs,world,h,memory,protocols,claim⟩

end Vive.Compiler.Correspondence.Tasks.History
