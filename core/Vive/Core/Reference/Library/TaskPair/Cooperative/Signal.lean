-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Cooperative.Steps

/-! The final token is set exactly when either completed
    task issues its error signal. Otherwise it retains
    its incoming bits. -/
namespace Vive.Core.Reference.Library.TaskPair.Cooperative

open TaskGroup.Scheduled (Mark Effects)
open Cancellation (Registry put)
open Vive.Memory (Interleave)
variable {id_ a b : UInt64} {before after : Registry} {pair_ : Pair p q}

def finalBits (a b bits : UInt64) := if a = 0 ∨ b = 0 then 1 else bits

private def writes : Mark → Bool | .atomic (.set _) => true | _ => false

private theorem combined {xs ys : List Mark} (order : Interleave xs ys log) :
    log.any writes = (xs.any writes || ys.any writes) := by
  induction order with
  | nil => rfl
  | left _ ih => simp [ih,Bool.or_assoc]
  | right _ ih => simp [ih,Bool.or_left_comm]

private theorem answers : (request id_ (status a)).any writes = true ↔ a = 0 := by
  by_cases ok : a = 0 <;> simp [status,ok,request,writes]

private theorem loads_ (h : Checks id_ b xs) : xs.any writes = false := by
  cases h <;> simp [loads,writes]

private theorem flag (run_ : Steps id_ bits xs last) : last = if xs.any writes then 1 else bits := by
  induction run_ with
  | nil => rfl
  | read _ ih => exact ih
  | set _ ih => simpa [writes,Cooperative.set] using ih

theorem Checks.signal (h : Checks id_ b xs) (run_ : Steps id_ bits log last)
    (order : Interleave (request id_ (status a)) (xs ++ request id_ (status b)) log) :
    last = finalBits a b bits := by
  rw [flag run_,combined order,List.any_append,loads_ h]
  simp only [finalBits,Bool.false_or,Bool.or_eq_true,answers]

end Vive.Core.Reference.Library.TaskPair.Cooperative
