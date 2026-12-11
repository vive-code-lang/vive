-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Callable
import Vive.Core.Reference.Scheduler.Execution

namespace Vive.Core.Reference.Scheduler

/-- Engine selected once when preparing a reusable host entry. -/
inductive Engine where
  | serial | scheduled

def Engine.select (graph : Checked) : Engine :=
  if graph.procs.any Capabilities.usesSchedule then .scheduled else .serial

@[simp] def Engine.run (engine : Engine) (graph : Checked) (root : CheckedProc) (args : Slots)
    (policy : RunPolicy) (fuel : Nat) (memory : Memory) : Result (Machine.Stop × Memory) :=
  match engine with
  | .serial => Machine.exec graph policy fuel (Machine.frame root args) [] memory
  | .scheduled => do
    let grants := Vive.Runtime.Service.Grants.ofEntry root.decl.capabilities.entry.model
    let out ← execute graph root args grants {} policy fuel memory
    return (out.stop,out.memory)

/-- Execute a callable entry with its actual host memory. Services and bank
    operations share the data machine's calls, byte regions and fault unwind. -/
def callable (graph : Checked) (root : CheckedProc) (args : Slots) (policy : RunPolicy)
    (fuel : Nat) (memory : Memory) : Result (Machine.Stop × Memory) := do
  unless graph.procs.any Capabilities.usesSchedule do
    return ← Engine.serial.run graph root args policy fuel memory
  Capabilities.checkCallableRoot graph root.decl.name
  Engine.scheduled.run graph root args policy fuel memory

theorem Engine.admitted (ok : Capabilities.checkCallableRoot graph root.decl.name = .ok ()) :
    (Engine.select graph).run graph root args policy fuel memory = callable graph root args policy fuel memory := by
  cases scheduled : graph.procs.any Capabilities.usesSchedule <;> simp [select,callable,scheduled,ok]
  rfl

end Vive.Core.Reference.Scheduler
