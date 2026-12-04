-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Atomic.Operands
import Vive.Core.Reference.Library.Adapter.Structure

/-! Public frames of the standard atomic operations. AtomicWord wraps the allocation handle as a one-field record. The wrapper consumes it on release, duplicates its identity on clone, and retains it through reads and updates. Only creation can return the ordinary failure status. -/
namespace Vive.C.Sync.Atomic

open Core.Reference (Value Slots)
open Core.Reference.Library
namespace Public

def result (op : Op) (ok : Bool) := if op = .create then ok else true

def writes : Op → Bool → Bool
  | .create,b => b
  | .load,_ | .modify _,_ | .compare,_ => true
  | _,_ => false

theorem initializes (s : Checked text) (ran : Atomic.run text h q = some out) :
    out.reply.output.isSome = writes q.op out.reply.ok ∧ out.reply.ok = result q.op out.reply.ok := by
  rw [s.run] at ran
  cases q <;> simp only [Code.eval,Request.op,Op.expected] at ran
  case create initial alloc => cases ran; cases alloc <;> exact ⟨rfl,rfl⟩
  all_goals obtain ⟨v,_,rfl⟩ := Option.map_eq_some'.mp ran
  case compare => simp only [Atomic.compare]; split <;> exact ⟨rfl,rfl⟩
  all_goals exact ⟨rfl,rfl⟩

def pack (w : UInt64) := some (Value.record [.word w])

def args : Request → Slots
  | .create x _ => #[word x,none]
  | .clone k | .load k => #[pack k,none]
  | .release k => #[pack k]
  | .store k x => #[pack k,word x]
  | .modify k _ x => #[pack k,word x,none]
  | .compare k x y => #[pack k,word x,word y,none]

def final_ (r : Reply) : Request → Slots
  | .create x _ => #[word x,r.output.bind pack]
  | .clone k => #[pack k,pack k]
  | .release _ => #[none]
  | .load k => #[pack k,r.output.map Value.word]
  | .store k x => #[pack k,word x]
  | .modify k _ x => #[pack k,word x,r.output.map Value.word]
  | .compare k x y => #[pack k,word x,word y,r.output.map Value.word]

namespace Probe
abbrev Sym := Adapter.Symbol Nat (Adapter.Payload Nat Empty)
abbrev Cells := Adapter.Structured Nat Empty

def num (i : Nat) : Sym := .word (.ref i)
def atom (i : Nat) : Sym := .object (.tuple [.word (.ref i)])

def params (self out : Sym) : Op → Cells
  | .create | .load => #[self,out]
  | .clone | .release => #[self]
  | .store => #[self,num 1]
  | .modify _ => #[self,num 1,out]
  | .compare => #[self,num 1,num 2,out]

def initial : Op → Cells
  | .clone => #[atom 0,.vacant]
  | .create => params (num 0) .vacant .create
  | op => params (atom 0) .vacant op

def reply (op : Op) (ok : Bool) := params (num 0) (if writes op ok then num 3 else .vacant) op
def final_ (op : Op) (ok : Bool) : Cells :=
  match op with
  | .clone => #[atom 0,atom 0]
  | .release => #[.vacant]
  | .create => #[num 0,if ok then atom 3 else .vacant]
  | op => params (atom 0) (num 3) op

structure Sample where
  call : Request
  val : UInt64
  policy : Core.RunPolicy
  memory_ : Core.Reference.Memory

def state (s : Sample) : Adapter.Env Nat Empty :=
  ⟨fun i => if i = 3 then s.val else ((Core.Reference.readArg s.call.args (.reg i)).toOption.getD 0),
    Empty.elim,s.policy,fun _ => s.memory_,0,#[]⟩

abbrev env := Adapter.World.structured state

theorem entry (q : Request) : (env ⟨q,val,policy,m⟩).slots (initial q.op) = Public.args q := by cases q <;> rfl

theorem issued (q : Request) : (env ⟨q,val,policy,m⟩).slots (params (num 0) .vacant q.op) = q.args := by cases q <;> rfl

theorem answered {r : Reply} (q : Request) (wrote : r.output.isSome = writes q.op r.ok) :
    (env ⟨q,r.output.getD 0,policy,m⟩).slots (reply q.op r.ok) = q.raw r.output ∧
    (env ⟨q,r.output.getD 0,policy,m⟩).slots (final_ q.op r.ok) = Public.final_ r q := by
  rcases r with ⟨ok,val⟩
  cases q <;> cases val <;> cases ok <;> first | exact ⟨rfl,rfl⟩ | contradiction

end Probe
end Public

end Vive.C.Sync.Atomic
