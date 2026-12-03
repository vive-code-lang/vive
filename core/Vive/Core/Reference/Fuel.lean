-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Machine

/-! A finite instruction budget approximates the ordinary reference
    machine. Once execution reaches a terminal state, every larger
    budget gives the same observation and final memory. -/
namespace Vive.Core.Reference.Machine

theorem exec_mono (done : exec p policy n f stack mem = .ok result) (enough : n ≤ fuel) :
    exec p policy fuel f stack mem = .ok result := by
  induction n generalizing f stack mem fuel with
  | zero => contradiction
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨step,advanced,rest⟩ := Result.bind_ok done
      rw [exec,advanced]
      cases step <;> first | exact rest | exact ih rest (by omega)

theorem exec_unique (left : exec p policy n f stack mem = .ok a) (right : exec p policy k f stack mem = .ok b) :
    a = b := by
  have h := exec_mono left (Nat.le_max_left n k)
  have t := exec_mono right (Nat.le_max_right n k)
  exact Except.ok.inj (h.symm.trans t)

end Vive.Core.Reference.Machine
