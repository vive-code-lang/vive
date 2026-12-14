-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Dense.Edit.Model
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply

/-! Allocation-free edits of a live prefix. Displaced owners move
    into the reply. Releasing the vector disposes of its residents. -/
namespace Vive.Core.Reference.Library.WordVector.Edit
open Collection.Dense.Edit Adapter

inductive Operation where | pop | replace | swap | swapRemove | release
  deriving DecidableEq

inductive Output
  | direct (words : Bool)
  | tagged (kind : ReplyKind)

def Output.scalar : Output → Bool
  | .direct words => words
  | .tagged k => k.scalar

namespace Operation
def name : Operation → String
  | .pop => "pop" | .replace => "replace" | .swap => "swap" | .swapRemove => "swap_remove" | .release => "release"
def all := [pop,replace,swap,swapRemove,release]
def arity : Operation → Nat | .pop | .release => 0 | .swapRemove => 1 | .replace | .swap => 2
def displaces : Operation → Bool | .swap | .release => false | _ => true

def signature (q : Operation) (p : CheckedProc) : List ReplyKind :=
  if q == .replace && p.decl.args.head?.map (·.ty) != some (.buf .word) then []
  else replyShapes p q.arity q.displaces

def ok (r : Request) : Operation → Bool
  | .pop => decide (r.n ≠ 0)
  | .replace | .swapRemove => decide (r.i < r.n)
  | .swap => decide (r.i < r.n ∧ r.j < r.n)
  | .release => true

def swapped (r : Request) := if h : r.i < r.n then r.moved h else r.items
def update (r : Request) : Operation → Array Value
  | .pop => r.items.pop
  | .replace => r.items.setIfInBounds r.i (.word r.second)
  | .swap => if h : r.i < r.n ∧ r.j < r.n then r.items.swap r.i r.j h.1 h.2 else r.items
  | .swapRemove => (swapped r).pop
  | .release => r.items

def observed (r : Request) : Operation → Value
  | .pop => r.items.back?.getD (.word 0)
  | .replace | .swapRemove => if h : r.i < r.n then r.items[r.i] else .word 0
  | .swap | .release => .word 0

def ports (q : Operation) (owner a b : α) : Array α :=
  match q with
  | .pop | .release => #[owner] | .swapRemove => #[owner,a] | .replace | .swap => #[owner,a,b]

def retained (q : Operation) (r : Request) :=
  if q = .release then none else if q.ok r then r.owner (q.update r) else r.owner r.items
def memory (q : Operation) (r : Request) :=
  if q = .release then Reference.release (.buffer r.cap r.items) r.mem else r.mem

structure Input (q : Operation) (form : Output) extends Request where
  scalar : form.scalar → ∃ n, q.observed toRequest = .word n

def withResult (q : Operation) (slots : Array α) (item : α) :=
  if q.displaces then slots.push item else slots

def spec (q : Operation) (form : Output) (x : q.Input form) : Call :=
  let r := x.toRequest
  let slots owner := q.ports owner (word r.first) (word r.second)
  let input := slots (r.owner r.items)
  let out := slots (q.retained r)
  match form with
  | .direct _ =>
    ⟨q.withResult input none,r.mem,r.policy,0,q.ok r,
      q.withResult out (if q.ok r then some (q.observed r) else none),q.memory r⟩
  | .tagged k =>
    ⟨replyArgs k.format input none,r.mem,r.policy,0,true,
      reply k.format out (q.ok r) (q.observed r),q.memory r⟩

theorem updated (q : Operation) (r : Request) : (q.update r).size ≤ r.cap ∧ r.cap < 2^64 := by
  refine ⟨Nat.le_trans ?_ r.valid,r.fit⟩
  cases q <;> simp [update,swapped,Request.moved] <;> split <;> simp

theorem rejected (q : Operation) (r : Request) (no : q.ok r = false) :
    q.retained r = r.owner r.items ∧ q.memory r = r.mem := by
  have keep : q ≠ .release := fun e => by rw [e] at no; contradiction
  simp [retained,memory,keep,no]

end Operation

structure Certificate (p : Checked) (proc : CheckedProc) (q : Operation) where
  form : ReplyKind
  shape : form ∈ q.signature proc
  worker : Implementation (q.spec (.tagged form)) p proc

theorem Certificate.edits (d : Certificate p proc q) (x : q.Input (.tagged d.form)) :
    (q.spec (.tagged d.form) x).runs p proc (d.worker.cost.bound 0) := d.worker.executes x

end Vive.Core.Reference.Library.WordVector.Edit
