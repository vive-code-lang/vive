-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Runtime.Service
import Vive.C.Sync.Runtime.Storage
import Vive.Core.Reference.Interleaving.Execution
import Vive.Core.Reference.Library.TaskGroup

/-! Call the selected task group under the physical synchronization provider. The public group retains its order, cancellation, storage and per-job callback results through every completed schedule. Both complete clients restore their physical tables whenever the original shared table was idle. -/
namespace Vive.C.Sync.Runtime

open Core.Reference (Slots Memory)
open Core.Reference.Scheduler (Activation World)
open Core.Reference.Interleaving
open Core.Reference.Library
open TaskGroup

abbrev Launch := Nat → Activation → Bool
variable (s : Installed text) (profiles : Profiles p)

def Returned (s : Installed text) (c : Choices) (p : Core.Checked) (cfg : Vive.Runtime.Service.RunOptions)
    (q : Core.CheckedProc) (policy : Core.RunPolicy) (args : Slots) (m : Memory) (host : State)
    (ticks : List Nat) (admit : Launch) (ok : Bool) (slots : Slots) (mem : Memory) (last : State) :=
  ∃ (w v : World) (banks : Array Vive.System.Row), ∃ grants saved, w.memory = m ∧ v.memory = mem ∧
    Hosted.run (driver s c) p cfg policy (Execution.start q args banks) (w,host) ticks admit =
      .ok (.returned (.returned ok slots) grants saved,v,last)

include profiles

theorem Installed.group (l : Scheduled.Public.Certificate src p q) (x : Group.Input)
    (valid : l.methods.valid x.prepared) (live : Group.live x (load l.methods.element h) clones flag)
    (ret : Returned s e p cfg q x.policy x.args x.memory h ticks admit ok slots mem k) :
    ∃ out, Prefix out slots ∧ Scheduled.Public.Report l.methods x (load l.methods.element h) clones flag (.returned ok out)
      mem (load l.methods.element k) := by
  obtain ⟨w,v,banks,_,_,m,rfl,run_⟩ := ret
  exact l.plan.output (s.service l.methods profiles valid) live rfl rfl m run_

theorem Installed.aggregate (l : Aggregate.Plan src p q) (x : Aggregate.Request l.c)
    (ret : Returned s e p cfg q x.policy x.args x.mem h ticks admit ok slots mem k) :
    Aggregate.Answer x ok slots mem ∧ (Idle h → Restored h k) := by
  obtain ⟨w,v,banks,_,_,m,rfl,run_⟩ := ret
  obtain ⟨x_,eq⟩ := l.executed (s.contract l.f.linked.group_.methods profiles) wait rfl rfl m run_
  exact ⟨x_,fun idle => restored idle eq⟩

theorem Installed.checksum (l : Checksum.Plan src p q) (x : Checksum.Request) (fn : x.step = l.term)
    (ret : Returned s e p cfg q x.policy x.args x.mem h ticks admit ok slots mem k) :
    Prefix (Checksum.slots x ok) slots ∧ Checksum.storage x ok mem ∧ (Idle h → Restored h k) := by
  obtain ⟨w,v,banks,_,_,m,rfl,run_⟩ := ret
  obtain ⟨vals,cost,eq⟩ := l.executed (s.contract l.methods.linked.group_.methods profiles) wait fn rfl rfl m run_
  exact ⟨vals,cost,fun idle => restored idle eq⟩

end Vive.C.Sync.Runtime
