-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Repeated.Linked

/-! The public checksum builds one job per index, using
    the one-based index as the seed. Its result folds the
    corresponding iterates with those same weights. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

open Repeated (iterate Num batch)
open Cancellation (packed)

structure Request where
  count : UInt64
  workers : UInt64
  rounds : UInt64
  key : UInt64
  step : Num
  policy : RunPolicy
  mem : Memory

def args (n w k : UInt64) : Slots := #[word n,word w,word k,none]
def out (n w k total : UInt64) : Slots := #[word n,word w,word k,word total]
def seed (i : Nat) := (i+1).toUInt64
def item (step : Num) (rounds : UInt64) (i : Nat) := iterate step (seed i) rounds.toNat

def sum (step : Num) (rounds : UInt64) : Nat → UInt64
  | 0 => 0
  | i+1 => sum step rounds i + item step rounds i * seed i

namespace Request

def args (x : Request) := Checksum.args x.count x.workers x.rounds
def size (x : Request) := x.count.toNat
def init (x : Request) := Reference.request x.policy x.mem x.size
def job (x : Request) := Repeated.items seed (fun _ => x.rounds)
def tasks (x : Request) (i : Nat) := batch i x.job
def buffer (x : Request) (i : Nat) := Value.buffer x.size (x.tasks i)
def worker (x : Request) (i : Nat) := item x.step x.rounds i
def result (x : Request) (i : Nat) := Lane.outcome true (.word (x.worker i))
def rows (x : Request) (i : Nat) := batch x.size (fun k => if k < i then none else some (x.result k))
def table (x : Request) (i : Nat) := Value.indexed (x.size-i) (x.rows i)
def total (x : Request) := sum x.step x.rounds
def output (x : Request) := out x.count x.workers x.rounds (x.total x.size)
def release (x : Request) (mem : Memory) := {mem with held := mem.held - x.size}

def group (x : Request) : Group.Input :=
  ⟨x.size,x.tasks x.size,by rw [tasks,Repeated.batch_size]; exact UInt64.toNat_lt _,x.key,x.workers,x.mem,x.policy⟩

@[simp] theorem length (x : Request) : x.group.jobs.size = x.size := Repeated.batch_size _
@[simp] theorem empty (x : Request) : x.buffer 0 = Value.buffer x.size #[] := by simp [buffer,tasks,batch]

end Request

end Vive.Core.Reference.Library.TaskGroup.Checksum
