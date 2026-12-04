-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Library
import Vive.C.Sync.Runtime.Tasks
import Vive.C.Sync.Runtime.Methods
import Vive.C.Sync.Shared.Ordering.Read

/-! Installation of the pthread and atomic synchronization runtime for
    a concrete source graph. The physical provider discharges the
    library's logical provider obligations. Use Installed.group,
    Installed.aggregate and Installed.checksum on arbitrary completed
    hosted schedules through the selected graph. -/
namespace ViveProofs.Protocols.Sync.Pthreads

open Vive.C.Sync.Runtime
open Vive.Core.Reference.Library
open Library (Body)

structure Installation (text : String) (files : Vive.Source.Files) (root name : String) (kind : Library.Contract) where
  body : Body files root name kind
  provider : Vive.C.Sync.Runtime.Installed text
  profiles : Profiles body.program

def install (text : String) (selection : Vive.Core.Result (Body files root name kind)) :
    Vive.Core.Result (Installation text files root name kind) := do
  let b ← selection
  if ok : Vive.C.Sync.Runtime.Installed text ∧ Profiles b.program then return ⟨b,ok.1,ok.2⟩
  throw "expected the pthread and atomic runtime and matching selected provider signatures"

def create (text : String) (files : Vive.Source.Files) (root name : String) := install text (Library.sharedNew files root name)
def shared (text : String) (files : Vive.Source.Files) (root name : String) := install text (Library.sharedCell files root name)
def edit (text : String) (files : Vive.Source.Files) (root name : String) := install text (Library.sharedEdit files root name)
def group (text : String) (files : Vive.Source.Files) (root name : String) := install text (Library.scheduledGroup files root name)
def aggregate (text : String) (files : Vive.Source.Files) (root name : String) := install text (Library.aggregate files root name)
def checksum (text : String) (files : Vive.Source.Files) (root name : String) := install text (Library.checksum files root name)

theorem result (s : Installation text files root name Library.Aggregate) (x : TaskGroup.Aggregate.Request s.body.protocol.c)
    (ran : Returned s.provider e s.body.program cfg s.body.proc x.policy x.args x.mem h ticks admit ok slots mem k) :
    TaskGroup.Aggregate.Answer x ok slots mem ∧ (Idle h → Restored h k) :=
  s.provider.aggregate s.profiles s.body.protocol x ran

theorem value (s : Installation text files root name Library.Checksum) (n w r : UInt64)
    (m : Vive.Core.Reference.Memory) (policy : Vive.Core.RunPolicy) :
    let x := s.body.protocol.input n w r m policy
    Returned s.provider e s.body.program cfg s.body.proc x.policy x.args x.mem h ticks admit ok slots mem k →
      Prefix (TaskGroup.Checksum.slots x ok) slots ∧ TaskGroup.Checksum.storage x ok mem ∧ (Idle h → Restored h k) := by
  intro x ran
  exact s.provider.checksum s.profiles s.body.protocol x rfl ran

end ViveProofs.Protocols.Sync.Pthreads
