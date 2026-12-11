-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Scheduled.History
import Vive.Memory.Runtime

/-! Primitive replies and the two local journals of a joined
cancellation protocol. The source proof and the native controllers
use the same ordered events and their interleaving. -/
namespace Vive.C.Sync.Joined

open Scheduled (Note)
open Atomic (Reply)
open Vive.Memory (Interleave)

def ack : Reply := ⟨true,none⟩
def val (w : UInt64) : Reply := ⟨true,some w⟩
def init (k : Option UInt64) : Reply := ⟨k.isSome,k⟩

def added (id n w : UInt64) : Note := ⟨.modify id .add n,val w⟩
def compared (id x y w : UInt64) : Note := ⟨.compare id x y,val w⟩
def sent (id : UInt64) : Note := ⟨.store id 1,ack⟩
def loaded (id w : UInt64) : Note := ⟨.load id,val w⟩
def cloned (id : UInt64) : Note := ⟨.clone id,ack⟩
def dropped (id : UInt64) : Note := ⟨.release id,ack⟩
def created (a : UInt64) (k : Option UInt64) : Note := ⟨.create a k,init k⟩

inductive Signals (k id trigger target : UInt64) : List Note → Prop
  | done : Signals k id trigger target [compared id trigger target trigger,sent k]
  | again (miss : w ≠ trigger) (more : Signals k id trigger target xs) :
    Signals k id trigger target (compared id trigger target w :: xs)

inductive Polls (t k add : UInt64) : List Note → Prop
  | again (tail : Polls t k add xs) : Polls t k add (loaded t 0 :: xs)
  | stop (signalled : w ≠ 0) : Polls t k add [loaded t w,added k add old,dropped k]

inductive Work (t k inc add : UInt64) : List Note → Prop
  | entry (tail : Polls t k add xs) : Work t k inc add (cloned k :: added k inc old :: xs)

structure Config where
  start : UInt64
  goal : UInt64
  before_ : UInt64
  cleanup : UInt64
  deriving Repr, DecidableEq

def Both (c : Config) (t k : UInt64) (xs : List Note) :=
  ∃ a b, Signals t k c.start c.goal a ∧ Work t k c.before_ c.cleanup b ∧ Interleave a b xs

end Vive.C.Sync.Joined
