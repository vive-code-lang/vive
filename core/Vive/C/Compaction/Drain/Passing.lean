-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Drain.Reader
import Vive.C.Compaction.Worker.Actions

/-! Close passes its resident cursor and either the next item slot
    or the caller's vector slot to a worker in the same unit. -/
namespace Vive.C.Compaction.Drain
open Into (dst)

def drainArgs (out : Scalar.Place) : List Route := [⟨resident,resident,true⟩,⟨out,dst,true⟩]
theorem sent (s : State α) : send s (drainArgs out) resident = s resident := by simp [send,drainArgs]
theorem resumed (s t : State α) : receive s t (drainArgs out) resident = t resident := by simp [receive,drainArgs]
theorem resumedOut (s t : State α) (ne : out ≠ resident) : receive s t (drainArgs out) out = t dst := by
  simp [receive,drainArgs,ne]

theorem Closes.taken (h : Closes lookup w t d) :
    routes s popArgs h.next.worker.params = some (drainArgs s2) := by rw [h.takes.parameters]; rfl

theorem Closes.ended (h : Closes lookup w t d) :
    routes s finishArgs h.finish.worker.params = some (drainArgs dst) := by rw [h.finishes.params]; rfl

end Vive.C.Compaction.Drain
