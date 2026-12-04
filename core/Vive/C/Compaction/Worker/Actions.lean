-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Worker.Budget

namespace Vive.C.Compaction

@[simp] theorem State.overwrite (s : State α) : (s.write p old).write p x = s.write p x := by
  funext i
  by_cases h : i = p <;> simp [State.write,h]

namespace Worker.Completes
variable {w : Worker} {s : State α}

theorem copy (tail : w.Completes lookup dst (s.write a x) out)
    (at_ : w.fetch pc = some (.test (.copy a b) dst dst)) (from_ : s b = some x) :
    w.Completes lookup pc s (out.after 1 []) :=
  tail.test at_ (by simp [Operation.step,from_])

theorem measure (tail : w.Completes lookup dst (s.write a (.word c.count.toUInt64)) out)
    (at_ : w.fetch pc = some (.test (.measure a b) dst dst)) (from_ : s.loadCursor b = some c) :
    w.Completes lookup pc s (out.after 1 []) :=
  tail.test at_ (by simp [Operation.step,from_])

theorem borrow (tail : w.Completes lookup dst (s.write a (.reference b)) out)
    (at_ : w.fetch pc = some (.test (.borrow a b) dst dst)) :
    w.Completes lookup pc s (out.after 1 []) :=
  tail.test at_ (by simp [Operation.step])

theorem zero (tail : w.Completes lookup (if n = 0 then yes else no) s out)
    (at_ : w.fetch pc = some (.test (.zero a) yes no)) (from_ : s a = some (.word n)) :
    w.Completes lookup pc s (out.after 1 []) :=
  tail.test at_ (by simp [Operation.step,from_])

end Worker.Completes
end Vive.C.Compaction
