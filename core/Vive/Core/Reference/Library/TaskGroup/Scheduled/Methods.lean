-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Lock
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Atomic
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Worker

/-! Check the independently replayable methods reached by a
    dispatcher and its lane. Each one receives the invocation
    arguments from its actual caller in the schedule. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.CallTree (Selection select?)

structure LaneMethods (l : Lane.Linked prog p q) where
  lock : Selection p l.lock.name
  unlock : Selection p l.unlock.name
  check : Selection p l.check.name
  request : Selection p l.request.name
  task : Task prog l.method

def methods? (l : Lane.Linked prog p q) : Option (LaneMethods l) := do
  return ⟨← select? p l.lock.name,← select? p l.unlock.name,← select? p l.check.name,
    ← select? p l.request.name,← task? l.worker⟩

structure Methods (l : Workers.Linked prog p q) where
  lane : LaneMethods l.lane
  retain : Selection p l.clone.name
  release : Selection p l.release.name
  child : Selection p l.shareToken.name
  retire : Selection p l.dropToken.name

def dispatch? (l : Workers.Linked prog p q) : Option (Methods l) := do
  return ⟨←methods? l.lane,←select? p l.clone.name,←select? p l.release.name,
    ← select? p l.shareToken.name,← select? p l.dropToken.name⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled
