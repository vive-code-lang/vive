import Vive.Core.Reference.ParallelReturn
import Vive.Core.Reference.CallExecution

/-! Complete reference worker executions under the continuation saved by a checked join. -/
namespace Vive.Core.Reference.ParallelReturn
open Machine

/-- Execute a checked worker in its caller, with the same result and memory as
    its separate run. An ordinary return resumes the caller. A modeled fault
    releases the suspended frames and preserves its original diagnostic. -/
def WorkerExecution (program : Checked) (policy : RunPolicy) (caller : Frame)
    (arm : Parallel.Arm) (yes no : Nat) : Prop :=
  ∀ (callee : CheckedProc), findProc program arm.name = .ok callee →
    callee.decl.nativeLeaf.isSome = false →
    ∀ (fuel : Nat) (mem : Memory) (outcome : Stop) (after : Memory),
      exec program policy fuel (frame callee (gatherArgs caller.slots arm.slots)) [] mem =
        .ok (outcome, after) →
      ∀ stack, CallExecution program policy caller (caller.save arm.slots [] yes no) stack fuel mem outcome after

/-- A whole-argument call embeds the complete ordinary callee execution in the caller. -/
theorem whole_argument_call_exec (caller : Frame)
    (call : caller.proc.code[caller.pc]? = some (.step (.call arm.name types arm.slots []) yes no)) :
    WorkerExecution program policy caller arm yes no := by
  intro callee resolved ordinary fuel mem outcome after done stack
  exact prepared_call_exec caller call (prepare_empty ..) resolved ordinary done stack

/-- A checked fork supplies each call and its real success and refusal continuations. -/
theorem site_worker_exec (caller : Frame) (admitted : Parallel.site caller.proc gate = .ok site) :
    WorkerExecution program policy {caller with pc := site.leftPC} site.left site.rightYes site.rightNo ∧
    WorkerExecution program policy {caller with pc := site.rightYes} site.right site.both site.leftOnly ∧
    WorkerExecution program policy {caller with pc := site.rightNo} site.right site.rightOnly site.neither := by
  obtain ⟨_,_,⟨_,left⟩,⟨_,rightYes,rightNo⟩⟩ := site_calls _ _ _ admitted
  exact ⟨whole_argument_call_exec _ left, whole_argument_call_exec _ rightYes, whole_argument_call_exec _ rightNo⟩

end Vive.Core.Reference.ParallelReturn
