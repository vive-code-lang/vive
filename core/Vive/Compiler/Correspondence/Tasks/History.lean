-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Account
import Vive.Compiler.Correspondence.Tasks.History.Answers
import Vive.Compiler.Correspondence.Tasks.History.Runs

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

theorem runs (cert : Observe.Certificate launch)
    (args : Provided v launch.body.proc launch.plan.inputs launch.plan.root slots) (size : v.base.length < UInt64.size) :
    Runs p launch.body.proc slots (Account cert v) := ⟨fun run => account cert args size run⟩

theorem scheduled (cert : Observe.Certificate launch)
    (args : Provided v launch.body.proc launch.plan.inputs launch.plan.root slots) (size : v.base.length < UInt64.size)
    (ran : Interleaving.Schedule.run p cfg policy (start launch.body.proc slots banks) w ticks = .ok (finish.task,next)) :
    ∃ log, Recorded (Scheduling.stock p cfg policy) id (start launch.body.proc slots banks) w ticks log finish.task next ∧
      Account cert v log finish :=
  (runs cert args size).scheduled ran

theorem hosted_run (cert : Observe.Certificate launch)
    (args : Provided v launch.body.proc launch.plan.inputs launch.plan.root slots) (size : v.base.length < UInt64.size)
    (ran : Interleaving.Hosted.run driver p cfg policy (start launch.body.proc slots banks) w ticks admission =
      .ok (finish.task,next)) :
    ∃ log, Recorded (Scheduling.driven driver p cfg policy admission) Prod.fst (start launch.body.proc slots banks)
      w ticks log finish.task next ∧ Account cert v log finish :=
  (runs cert args size).hosted_run ran

theorem executed (cert : Observe.Certificate launch)
    (args : Provided v launch.body.proc launch.plan.inputs launch.plan.root slots) (size : v.base.length < UInt64.size)
    (ran : Scheduler.execute p launch.body.proc slots (grants launch.body.proc) cfg policy fuel mem = .ok receipt)
    (ordinary : receipt.stop = .returned tag outputs) :
    let initial := Scheduler.boot launch.body.proc slots (grants launch.body.proc) mem 17
    ∃ count ≤ fuel, ∃ log banks world, let done := Returned.mk tag outputs receipt.held banks
      Recorded (Scheduling.stock p cfg policy) id initial.1 initial.2 (List.range count) log done.task world ∧
        world.memory = receipt.memory ∧ world.protocols = receipt.protocols ∧ Account cert v log done :=
  (runs cert args size).executed ran ordinary

end Vive.Compiler.Correspondence.Tasks.History
