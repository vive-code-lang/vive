-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Preserving.Linked

/-! This client aggregates a queue of one-based record
    identifiers. Its selected configuration permits an
    exceptional identifier and a prior cancellation request.
    The weighted total includes each original position. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

open Repeated (batch)
open Preserving (job)

structure Config where
  count : UInt64
  position : UInt64
  selector : UInt64
  value : UInt64
  stop : UInt64
  offset : UInt64
  penalty : UInt64
  bad : UInt64
  deriving Repr, DecidableEq

def Config.size (c : Config) := c.count.toNat

structure Request (c : Config) where
  workers : UInt64
  reject : UInt64
  key : UInt64
  policy : RunPolicy
  mem : Memory

def args (workers reject : UInt64) : Slots := #[word workers,word reject,none]
def output (workers reject value : UInt64) : Slots := #[word workers,word reject,word value]

namespace Request
variable {c : Config} (x : Request c)

def args := Aggregate.args x.workers x.reject
def prior := x.reject == c.stop
def special := x.reject == c.selector
def changeAt (i : Nat) := (i.toUInt64 == c.position) && x.special
def val (i : Nat) := if x.changeAt i then c.value else Repeated.oneBased i
def job (i : Nat) := Preserving.job (x.val i)
def status (i : Nat) := Preserving.status c.bad (x.val i)
def entry (i : Nat) := Lane.outcome (x.status i) (x.job i)
def initial := batch c.size x.val
def tasks (n : Nat) := batch n x.job
def buffer (n : Nat) := Value.buffer c.size (x.tasks n)
def rows (n : Nat) := batch c.size (fun i => if i < n then none else some (x.entry i))
def table (n : Nat) := Value.indexed (c.size-n) (x.rows n)

def weight (i : Nat) := x.val i * Repeated.oneBased i
def fold (weights : Nat → UInt64) : Nat → UInt64
  | 0 => 0
  | k+1 => fold weights k + weights k

def subtotal (n : Nat) := fold x.weight n

def starting (k : Nat) := if x.prior then k.toUInt64 else 0
def stopped (ran : Bool) := if ran then Preserving.stopped c.bad x.initial x.prior else x.prior
def bonus (c : Config) (flag : Bool) := c.penalty * Group.bits flag
def bias (ran : Bool) := if ran then x.starting c.size else c.offset
def answer (ran : Bool) := (x.bias ran + x.subtotal c.size) + bonus c (x.stopped ran)
def output (ran : Bool) := Aggregate.output x.workers x.reject (x.answer ran)

def init := Reference.request x.policy x.mem c.size
def funded : Request c := {x with mem := x.init.2}
def release (c : Config) (mem : Memory) := {mem with held := mem.held-c.size}
def group : Group.Input := ⟨c.size,x.tasks c.size,by rw [tasks,Repeated.batch_size]; exact UInt64.toNat_lt _,x.key,x.workers,x.mem,x.policy⟩

@[simp] theorem length : x.group.jobs.size = c.size := Repeated.batch_size _

end Request

end Vive.Core.Reference.Library.TaskGroup.Aggregate
