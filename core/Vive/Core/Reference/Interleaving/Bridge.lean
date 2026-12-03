-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Bridge.Allocation
import Vive.Core.Reference.Interleaving.Bridge.Sites

/-! Executable evidence for switching between the Reference engines.
    The serial and worker trees agree on finite stop and memory
    observations. Allocating graphs use the default scheduler options. -/
namespace Vive.Core.Reference.Interleaving.Bridge

def declarations (p : Checked) : Program := {records := p.records,procs := p.procs.map (·.decl)}

structure Certificate (p : Checked) (name : String) where
  arms : Arms.Certificate (declarations p) p name
  sites : Sites.replayable p
  allocations : Allocation.Profile p arms.scope.proc

def Certificate.arbitrary (_ : Certificate p name) :=
  p.procs.all fun q => q.code.all fun i => (Scheduler.allocation? q.decl i).isNone

def certify (p : Checked) (name : String) : Result (Certificate p name) := do
  let arms ← Arms.certify (declarations p) p name
  if replay : Sites.replayable p then
    if alloc : Allocation.Profile p arms.scope.proc then return ⟨arms,replay,alloc⟩
    throw "the worker bank may have issued before this allocation"
  throw "a dispatch site lacks a serial replay"

end Vive.Core.Reference.Interleaving.Bridge
