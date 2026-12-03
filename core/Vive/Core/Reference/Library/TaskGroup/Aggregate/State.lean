-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Tables
import Vive.Core.Reference.Library.Transfer.Landing

/-! Interpret the cursor in the three loops. The job value
    and weight come from the current index while collecting
    results, and its predecessor while draining the queue. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

open Adapter (Payload Structured Symbol Number)
inductive Label where
  | workers | reject | index | next | prev | kept | val | last
  | acc | weighted | back | plus | more | flag | bonus | raised
  deriving DecidableEq

inductive Object where | token | empty | jobs | inserted | popped | rest | full | rows | taken deriving DecidableEq
abbrev Item := Payload Label Object
abbrev Cell := Symbol Label Item
abbrev Cells := Structured Label Object
abbrev Num := Number Label
abbrev Point := Transfer.Point Label Item

structure State (c : Config) where
  x : Request c
  i : Nat := 0
  kept : Nat := 0
  acc : UInt64 := 0
  flag : Bool := false
  saved : Slots := #[]

variable {c : Config}

def State.scalar (s : State c) : Label → UInt64
  | .workers => s.x.workers
  | .reject => s.x.reject
  | .index => s.i.toUInt64
  | .next => Repeated.oneBased s.i
  | .prev => (s.i-1).toUInt64
  | .kept => s.kept.toUInt64
  | .val => s.x.val s.i
  | .last => s.x.val (s.i-1)
  | .acc => s.acc
  | .weighted => s.x.weight s.i
  | .back => s.x.weight (s.i-1)
  | .plus => s.acc + s.x.weight s.i
  | .more => s.acc + s.x.weight (s.i-1)
  | .flag => Group.bits s.flag
  | .bonus => Request.bonus c s.flag
  | .raised => s.acc + Request.bonus c s.flag

def State.object (s : State c) : Object → Value
  | .token => .record [.record [.word s.x.key]]
  | .empty => s.x.buffer 0
  | .jobs => s.x.buffer s.i
  | .inserted => s.x.buffer (s.i+1)
  | .popped => s.x.buffer (s.i-1)
  | .rest => s.x.buffer s.kept
  | .full => s.x.table s.kept
  | .rows => s.x.table s.i
  | .taken => s.x.table (s.i+1)

def State.memory (s : State c) : Nat → Memory
  | 1 => s.x.init.2
  | 2 => Request.release c s.x.mem
  | _ => s.x.mem

inductive Phase where
  | idle | allocate (ok : Bool) | building (selected triggers : Bool) | built (pause : Bool)
  | read (ok : Bool) | completed | take | empty
  deriving DecidableEq

def State.matches (s : State c) := s.i.toUInt64 == c.position
def State.valid (s : State c) : Phase → Prop
  | .idle => True
  | .allocate b => s.x.init.1 = b
  | .building select_ trigger => s.i < c.size ∧ s.x.special = select_ ∧ s.matches = trigger
  | .built pause => s.i = c.size ∧ s.x.prior = pause
  | .read ok => s.i < c.size ∧ s.x.status s.i = ok
  | .completed => s.i = c.size
  | .take => 0 < s.i
  | .empty => s.i = 0

def State.env (s : State c) : Adapter.Env Label Object := ⟨s.scalar,s.object,s.x.policy,s.memory,0,s.saved⟩
abbrev State.view (s : State c) := s.env.structured
abbrev Sample (c : Config) (phase : Phase) := {s : State c // s.valid phase}
abbrev env (c : Config) (phase : Phase) (s : Sample c phase) := s.val.view

def w (name : Label) : Cell := .word (.ref name)
def o (name : Object) : Cell := .object (.atom name)
def num (n : UInt64) : Cell := .word (.lit n)
def record (n : Num) : Item := .tuple [.word n]
def fresh (c : Config) (select_ trigger : Bool) := record (if trigger && select_ then .lit c.value else .ref .next)
def payload (ok : Bool) : Item := .tuple [.word (.lit (if ok then 0 else 1)),record (.ref .val)]
def request : Cells := #[w .workers,w .reject,.vacant]
def final_ : Cells := #[w .workers,w .reject,w .acc]
def unused : Cells := #[.vacant]
def live : Cells := #[o .token]
def poll : Cells := #[o .token,.vacant]
def polled : Cells := #[o .token,w .flag]
def callArgs : Cells := #[o .token,o .jobs,w .workers,.vacant]
def received (ran : Bool) : Cells := #[o .token,o .rest,w .workers,if ran then o .full else .vacant]

theorem State.item (s : State c) (ok : s.valid (.building a b)) :
    (fresh c a b).value s.env = s.x.job s.i := by
  obtain ⟨_,rfl,rfl⟩ := ok
  unfold fresh
  change (record (if s.x.changeAt s.i then .lit c.value else .ref .next)).value s.env =
    Value.record [.word (if s.x.changeAt s.i then c.value else Repeated.oneBased s.i)]
  split <;> rfl

theorem State.le (s : State c) (h : s.i < c.size) : s.i.toUInt64.toNat = s.i :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h (UInt64.toNat_lt _))

end Vive.Core.Reference.Library.TaskGroup.Aggregate
