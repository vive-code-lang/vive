-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Execution
import Vive.Compiler.Correspondence.Tasks.History.Part
import Vive.Compiler.Correspondence.Tasks.History.Record

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Interleaving.Execution (start)

/-- An account extracted from every completed chronological
    projection at the root applies to all concrete schedulers. -/
structure Runs (p : Checked) (q : CheckedProc) (slots : Slots) (claim : List Stamp → Returned → Prop) : Prop where
  extract : ∀ {banks log finish}, Part p [] log (start q slots banks) finish → claim log finish

variable {finish : Returned} {claim : List Stamp → Returned → Prop}

theorem Runs.scheduled (runs : Runs p q slots claim)
    (ran : Interleaving.Schedule.run p cfg policy (start q slots banks) w ticks = .ok (finish.task,next)) :
    ∃ log, Recorded (Scheduling.stock p cfg policy) id (start q slots banks) w ticks log finish.task next ∧
      claim log finish := by
  obtain ⟨log,history⟩ := stock_log ran
  exact ⟨log,history,runs.extract history.stock.part⟩

/-- The same account holds when a driver supplies native replies
    and chooses admission at each scheduled launch. -/
theorem Runs.hosted_run (runs : Runs p q slots claim)
    (ran : Interleaving.Hosted.run driver p cfg policy (start q slots banks) w ticks admission =
      .ok (finish.task,next)) :
    ∃ log, Recorded (Scheduling.driven driver p cfg policy admission) Prod.fst (start q slots banks)
      w ticks log finish.task next ∧ claim log finish := by
  obtain ⟨log,history⟩ := hosted_log ran
  exact ⟨log,history,runs.extract history.hosted.part⟩

abbrev grants (q : CheckedProc) := Runtime.Service.Grants.ofEntry q.decl.capabilities.entry.model

/-- Recover the account from the built-in scheduled executor's
    receipt. Its memory and protocols agree with the final world
    of the recorded run from its actual boot state. -/
theorem Runs.executed (runs : Runs p q slots claim)
    (ran : Scheduler.execute p q slots (grants q) cfg policy fuel mem = .ok receipt)
    (ordinary : receipt.stop = .returned tag outputs) :
    let initial := Scheduler.boot q slots (grants q) mem 17
    ∃ count ≤ fuel, ∃ log banks world, let done := Returned.mk tag outputs receipt.held banks
      Recorded (Scheduling.stock p cfg policy) id initial.1 initial.2 (List.range count) log done.task world ∧
        world.memory = receipt.memory ∧ world.protocols = receipt.protocols ∧ claim log done := by
  obtain ⟨n,bound,bs,world,run,memory,protocols⟩ := Interleaving.Schedule.executed_prefix ran
  rw [ordinary] at run
  obtain ⟨log,h,claim⟩ := Runs.scheduled (finish := ⟨tag,outputs,receipt.held,bs⟩) runs run
  exact ⟨n,bound,log,bs,world,h,memory,protocols,claim⟩

end Vive.Compiler.Correspondence.Tasks.History
