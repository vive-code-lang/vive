-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Storage
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Provider
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Public.Serial

/-! Retain both the linked library and the plan for its
    hosted public invocation in the source certificate. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled.Public

structure Certificate (source : Program) (p : Checked) (q : CheckedProc) where
  methods : Group.Linked source p q
  plan : Plan methods

def certify? (source : Program) (p : Checked) (q : CheckedProc) : Option (Certificate source p q) := do
  let methods ← Group.link? source p q
  return ⟨methods,←plan? methods⟩

end Vive.Core.Reference.Library.TaskGroup.Scheduled.Public
