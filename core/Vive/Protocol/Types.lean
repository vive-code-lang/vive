-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! The channel, publication and settlement vocabulary shared by the compiler and protocol models. -/

namespace Vive.Protocol

inductive Kind where
  | word | bit
  deriving DecidableEq, Repr

inductive Value where
  | word (n : UInt64)
  | bit (b : Bool)
  deriving DecidableEq, Repr

def Value.kind : Value → Kind
  | .word _ => .word
  | .bit _ => .bit

def Value.bits : Value → UInt64
  | .word n => n
  | .bit false => 0
  | .bit true => 1

end Vive.Protocol

namespace Vive.Channel

open Protocol (Kind Value)

inductive Side where | tx | rx
  deriving Repr, DecidableEq

structure Rights where
  tx : Bool := false
  rx : Bool := false
  deriving Repr, DecidableEq

inductive Op where
  | send (blocking : Bool) (v : Value)
  | recv (blocking : Bool) (kind : Kind)
  | close (side : Side)
  | matches (v : Value)
  | wasClosed
  deriving Repr, DecidableEq

end Vive.Channel

namespace Vive.AtomicLibrary

inductive Ty where
  | root | writer | reader | granted | observed
  deriving DecidableEq, Repr

inductive Op where
  | publish (value : Nat)
  | poll
  | read
  deriving Repr

end Vive.AtomicLibrary

namespace Vive.Interface.Settlement

inductive Phase where
  | fresh | uncertain | committed | abandoned
  deriving DecidableEq, Repr

inductive Action where
  | submit | reconcile | abandon
  deriving Repr

inductive Outcome where
  | applied | unapplied
  deriving DecidableEq, Repr

end Vive.Interface.Settlement

namespace Vive.ProtocolLibrary

open Interface.Settlement (Phase Action Outcome)

inductive Ty where
  | empty | live (phase : Phase) | settled
  deriving DecidableEq, Repr

inductive Op where
  | invoke (op : Action)
  | finish (r : Outcome)
  | poll
  deriving Repr

end Vive.ProtocolLibrary
