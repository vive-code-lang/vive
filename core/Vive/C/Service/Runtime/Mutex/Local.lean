-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Mutex.Phase

/-!
# Reading the saved result after unlocking

All return expressions in the checked helper family depend only
on the current thread or a literal. Other threads may update the
monitor after unlock without affecting the returned boolean.
-/
namespace Vive.C.Service.Runtime.Mutex

theorem local_result (cert : Certificate files mode) (parsed : program files mode method = some code)
    (m : Monitor) (w : Memory m) (f : Frame) : code.reply (bind_ m w f) = code.reply f := by
  have eq := Option.some.inj (parsed.symm.trans (cert.program method))
  rw [eq]
  cases method <;> cases m <;> rfl

theorem peers_wait (cert : Certificate files mode) (parsed : program files mode method = some code)
    (holds : code.mutex = some m) : method.monitor = m := by
  have eq := Option.some.inj (parsed.symm.trans (cert.program method))
  rw [eq] at holds
  cases method <;> first | contradiction | exact Option.some.inj holds

end Vive.C.Service.Runtime.Mutex
