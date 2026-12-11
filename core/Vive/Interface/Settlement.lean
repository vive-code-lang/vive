-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Interface.Spec
import Vive.Resource.Receipt

/-! External transaction effects and the receipt a completed transaction issues. -/

namespace Vive.Interface.Settlement

structure Network where
  delivered : Bool
  ack : Bool
  deriving Repr

/-- The raw state counts externally visible applications. Submitting twice
    after a lost acknowledgment really can apply the operation twice.
    Reconciliation assumes durable, *definitive* knowledge of this attempt:
    a negative result excludes a future late delivery. -/
def invoke : Action → Nat → Network → Option (Bool × Nat)
  | .submit, n, e => some (e.delivered && e.ack, if e.delivered then n+1 else n)
  | .reconcile, n, _ => some (decide (0 < n), n)
  | .abandon, n, _ => some (true, n)

def rep : Phase → Nat → Prop
  | .fresh, n | .abandoned, n => n = 0
  | .uncertain, n => n ≤ 1
  | .committed, n => n = 1

def post : Outcome → Nat → Prop
  | .applied, n => n = 1
  | .unapplied, n => n = 0

end Vive.Interface.Settlement

namespace Vive.TaskProtocol.Transaction

def terminal : Interface.Settlement.Outcome → Resource.Terminal
  | .applied => .finish
  | .unapplied => .abort

end Vive.TaskProtocol.Transaction
