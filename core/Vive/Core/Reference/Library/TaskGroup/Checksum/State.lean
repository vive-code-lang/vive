-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Checksum.Tables
import Vive.Core.Reference.Library.Transfer.Landing

/-! Interpret the job buffer, remaining result cells, index
    and running sum at a point in either loop. Phase
    conditions justify the actual test or allocation branch. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

open Adapter (Payload Structured Symbol Number)
inductive Label where | count | workers | rounds | index | next | val | acc | weighted | plus deriving DecidableEq
inductive Object where | token | empty | jobs | inserted | full | results | taken deriving DecidableEq
abbrev Item := Payload Label Object
abbrev Cell := Symbol Label Item
abbrev Cells := Structured Label Object
abbrev Point := Transfer.Point Label Item

def scalar (x : Request) (i : Nat) : Label → UInt64
  | .count => x.count
  | .workers => x.workers
  | .rounds => x.rounds
  | .index => i.toUInt64
  | .next => seed i
  | .val => x.worker i
  | .acc => x.total i
  | .weighted => x.worker i * seed i
  | .plus => x.total (i+1)

def object (x : Request) (i : Nat) : Object → Value
  | .token => .record [.record [.word x.key]]
  | .empty => x.buffer 0
  | .jobs => x.buffer i
  | .inserted => x.buffer (i+1)
  | .full => x.table 0
  | .results => x.table i
  | .taken => x.table (i+1)

def memory (x : Request) : Nat → Memory
  | 1 => x.init.2
  | 2 => x.release x.mem
  | 3 => x.release (x.release x.mem)
  | _ => x.mem

inductive Phase where | idle | alloc (ok : Bool) | more | done deriving DecidableEq

def valid (x : Request) (i : Nat) : Phase → Prop
  | .idle => True
  | .alloc b => x.init.1 = b
  | .more => i < x.size
  | .done => i = x.size

structure Sample (b : Phase) where
  x : Request
  i : Nat
  valid_ : valid x i b
  saved : Slots := #[]

def inst (x : Request) (i : Nat) (saved : Slots) : Adapter.Env Label Object :=
  ⟨scalar x i,object x i,x.policy,memory x,0,saved⟩
abbrev parameters (s : Sample b) := inst s.x s.i s.saved
abbrev env (s : Sample b) := (parameters s).structured

def w (name : Label) : Cell := .word (.ref name)
def o (name : Object) : Cell := .object (.atom name)
def input : Cells := #[w .count,w .workers,w .rounds,.vacant]
def output : Cells := #[w .count,w .workers,w .rounds,w .acc]
def job : Item := .tuple [.word (.ref .next),.word (.ref .rounds)]
def result : Item := .tuple [.word (.lit 0),.word (.ref .val)]
def unused : Cells := #[.vacant]
def tokenArgs : Cells := #[o .token]
def runArgs : Cells := #[o .token,o .jobs,w .workers,.vacant]
def returned : Cells := #[o .token,o .empty,w .workers,o .full]

theorem Sample.bound (s : Sample .more) : s.i.toUInt64.toNat = s.i :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_trans s.valid_ (UInt64.toNat_lt _))

theorem Sample.lt (s : Sample .more) : s.i.toUInt64 < s.x.count := by
  rw [UInt64.lt_iff_toNat_lt,s.bound]
  exact s.valid_

theorem Sample.last (s : Sample .done) : s.i.toUInt64 = s.x.count := by
  rw [show s.i = s.x.size from s.valid_]
  exact UInt64.ofNat_toNat

theorem Sample.calls (s : Sample .done) : (env s).slots runArgs = s.x.group.args := by
  change #[_,some (s.x.buffer s.i),_,_] = _
  rw [show s.i = s.x.size from s.valid_]
  rfl

theorem Sample.reply (s : Sample b) :
    (env s).slots returned = Repeated.full s.x.group (fun i => .word (s.x.worker i)) := by
  change #[_,some (s.x.buffer 0),_,some (s.x.table 0)] = _
  rw [Request.empty,Repeated.full,Request.length]
  simp only [Request.table,Request.rows,Nat.not_lt_zero,↓reduceIte,Nat.sub_zero]
  rfl

end Vive.Core.Reference.Library.TaskGroup.Checksum
