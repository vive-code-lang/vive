-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Construction
import Vive.Core.Reference.Library.SharedEdit
import Vive.Core.Reference.Library.SharedCell
import Vive.Core.Reference.Library.TaskGroup
import Vive.Core.Reference.Library.BorrowedCallback.Client
import Vive.Core.Reference.Library.VisitLines
import Vive.Core.Reference.Library.TaskPair
import Vive.Core.Reference.Library.Cancellation.Provider
import Vive.Core.Reference.Library.ReadJobs.Provider

/-! Select the source-defined protocol of a monomorphized library
    body. These certificates refer to the selected graph and carry
    the matched request/reply contract. -/
namespace Vive.Core.Reference.Library.Protocols

inductive Instance (p : Checked) (proc : CheckedProc)
  | worker (role : ReadJobs.Client) (bound : role.bound p proc)
  | cancellation (op : Cancellation.Operation) (checked : op.checked p proc)
  | shared (callbacks : SharedEdit.Bindings) (checked : SharedEdit.checked p proc callbacks)
  | construction (callbacks : Construction.Bindings) (checked : Construction.checked p proc callbacks)

def Instance.inputs : Instance p proc → Dialogue.Cells
  | .worker role _ => role.inputs
  | .cancellation op _ => op.inputs
  | .shared .. => SharedEdit.inputs
  | .construction .. => Construction.inputs

def Instance.script : Instance p proc → Dialogue.Script
  | .worker role _ => role.script
  | .cancellation op _ => op.script
  | .shared callbacks _ => callbacks.script
  | .construction callbacks _ => callbacks.script

theorem Instance.behavior (i : Instance p proc) : Dialogue.Implements p proc i.inputs i.script := by
  cases i with
  | worker role bound => exact ReadJobs.Client.implements (Bool.and_eq_true_iff.mp bound).1
  | cancellation op verified => exact verified.behavior
  | shared callbacks verified => exact SharedEdit.implements verified
  | construction callbacks verified => exact Construction.implements verified

private def usesWorker (p : Checked) := p.procs.any fun q =>
  ["worker_start","worker_cancel","worker_join"].contains (Identifier.short q.decl.sourceName)

/-- The member name identifies the candidate contract. The reader then
    checks the selected instructions, actual requests and return frames. -/
def assess (p : Checked) (q : CheckedProc) : Option (Result (Instance p q)) :=
  let member := Identifier.short q.decl.sourceName
  if member = "publish_or_discard" then
    some <| match Construction.bindings? p q with
      | some ⟨b,h⟩ => .ok (.construction b h)
      | none => .error "the selected calls or results do not implement publish_or_discard"
  else if let some op := Cancellation.Operation.named member then
    some <| if valid : op.checked p q then .ok (.cancellation op valid)
      else .error "the selected atomic call, ABI or public reply differs from the token protocol"
  else if member = "shared_with" then
    some <| match SharedEdit.bindings? p q with
      | some ⟨b,h⟩ => .ok (.shared b h)
      | none => .error "the selected calls or restored values differ from the shared edit protocol"
  else if let some client := ReadJobs.Client.named member then
    if usesWorker p then
      some <| if ok : client.verified p q then
        if declared : decide (Dialogue.Issued p client.script) then
          .ok (.worker client (Bool.and_eq_true_iff.mpr ⟨ok,declared⟩))
        else .error "the worker reply layout differs from its declared ABI"
      else .error "the selected worker invocations or returned values differ from the read protocol"
    else none
  else none

end Vive.Core.Reference.Library.Protocols
