-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Scheduled.Profile

/-! A note is the actual primitive request and its published reply. The allocator's returned address can be recovered from a successful creation. The observer discards local instructions, retaining all atomic interactions in chronological order. -/
namespace Vive.C.Sync.Scheduled

open Core.Reference (Value Slots Effect)
open Core.Reference.Interleaving.CallTree (Observe)
open Atomic (Request Op Reply)

structure Note where
  call : Request
  reply : Reply
  deriving Repr, DecidableEq

def position : Op → Option Nat
  | .create | .load => some 1
  | .modify _ => some 2
  | .compare => some 3
  | _ => none

def atWord (xs : Slots) (i : Nat) : Option UInt64 := match xs[i]? with | some (some (.word n)) => some n | _ => none

def hear (sym : String) (args : Slots) (out : Effect) : Option Note := do
  let op ← Atomic.named sym
  let val := (position op).bind (atWord out.slots)
  let q ← Atomic.operands op args val
  return ⟨q,⟨out.ok,val⟩⟩

def observe : Observe Note where
  operation _ _ _ _ := []
  answer d args _ out := match d.nativeLeaf with
    | some (.external sym) => (hear sym args out).toList
    | _ => []

theorem quiet : Core.Reference.Interleaving.CallTree.Quiet observe := fun _ _ _ _ _ => rfl

theorem at_ {q : Request} (lib : Atomic.Checked text) (ran : Atomic.run text h q = some out) :
    (position q.op).bind (atWord (q.raw out.reply.output)) = out.reply.output := by
  obtain ⟨wrote,_⟩ := Atomic.Public.initializes lib ran
  cases q <;> cases eq : out.reply.output <;> rw [eq] at wrote <;> first | rfl | contradiction

theorem allocated {q : Request} (lib : Atomic.Checked text) (ran : Atomic.run text h q = some out) :
    q.allocation out.reply.output := by
  cases q <;> try trivial
  case create x alloc =>
    rw [lib.run] at ran
    cases ran
    cases alloc <;> rfl

theorem heard {q : Request} (lib : Atomic.Checked text) (ran : Atomic.run text h q = some out) :
    hear q.op.symbol q.args (q.response out.reply m) = some ⟨q,out.reply⟩ := by
  unfold hear
  rw [Atomic.named_symbol]
  change (Atomic.operands q.op q.args ((position q.op).bind (atWord (q.raw out.reply.output)))).bind _ = _
  simp [at_ lib ran,q.operands (allocated lib ran),Atomic.Request.response]

def Step (text : String) (heap : Atomic.Heap) (n : Note) (after_ : Atomic.Heap) :=
  ∃ out, Atomic.Ready heap n.call ∧ Atomic.run text heap n.call = some out ∧ n.reply = out.reply ∧ after_ = out.heap

end Vive.C.Sync.Scheduled
