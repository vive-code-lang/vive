-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Swap.Ring
import Vive.Core.Reference.Library.WordDeque.Scalar
import Vive.Core.Reference.Library.Adapter.Structure

/-! Swap exchanges two positions. Swap-removal exchanges the target
    with the chosen endpoint and pops that endpoint, publishing the
    original target. All positions refer to logical deque order. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Swap
open Adapter

inductive Operation where | swap | remove (side : Side)
  deriving DecidableEq
def first (r : Request α) := r.a.toNat
def selected (r : Request α) := r.deq.get (first r)
def bucket (r : Request α) := r.deq.pos (first r)
def cut (r : Request α) := r.deq.image.take (bucket r)
def wraps (r : Request α) := decide (r.deq.head+1 = r.deq.cap)

namespace Operation
def all : List Operation := [.swap,.remove .front,.remove .back]
theorem covers (q : Operation) : q ∈ all := by rcases q with _ | (_ | _) <;> decide
def name : Operation → String | .swap => "swap" | .remove s => "swap_remove_" ++ s.name
def arity : Operation → Arity | .swap => .two | _ => .one
def second (r : Request α) : Operation → Nat | .swap => r.b.toNat | .remove s => r.deq.endIndex s
def endpoint (q : Operation) (r : Request α) := r.deq.pos (q.second r)
def gap (q : Operation) (r : Request α) := r.deq.gap (first r) (q.second r)
def exchanged (q : Operation) (r : Request α) := r.deq.swap (first r) (q.second r)
def done (r : Request α) : Operation → Ring α
  | .swap => exchanged .swap r
  | .remove s => r.deq.swapRemove s (first r)
def eligible (q : Operation) (r : Request α) := first r < r.deq.len ∧ (q = .swap → r.b.toNat < r.deq.len)
instance (q : Operation) (r : Request α) : Decidable (q.eligible r) := inferInstanceAs (Decidable (_ ∧ _))
def output (q : Operation) (r : Request α) := if q.eligible r then q.done r else r.deq
def value (q : Operation) (r : Request α) := if q = .swap then .word 0 else Resident.value (selected r)
def observed (q : Operation) (r : Request α) := if q.eligible r then some (q.value r) else none
def spec (q : Operation) (r : Request α) : Call :=
  let answer := q.observed r
  let out := q.arity.frame (some (q.output r).owner) (word r.a) (word r.b)
    (word (if answer.isSome then 0 else 1)) (some (answer.getD (.word 0)))
  ⟨r.args false q.arity,r.mem,r.policy,0,true,out,r.mem⟩

theorem valid (q : Operation) (r : Request α) : (q.output r).Valid ∧ (q.output r).cap = r.deq.cap := by
  unfold output
  split
  · rename_i can
    cases q
    · exact ⟨r.valid.swap ..,rfl⟩
    · have ne : r.deq.len ≠ 0 := by have := can.1; omega
      exact ⟨r.valid.swapRemove _ ne _,by simp [done,Ring.swapRemove]⟩
  · exact ⟨r.valid,rfl⟩
variable {r : Request α}
theorem other {q : Operation} (h : q.eligible r) : q.second r < r.deq.len := by
  cases q
  · exact h.2 rfl
  · have := h.1; exact Ring.end_live (by omega) _
theorem indices {q : Operation} (h : q.eligible r) : first r < r.deq.cap ∧ q.second r < r.deq.cap :=
  ⟨Nat.lt_of_lt_of_le h.1 r.valid.bound,Nat.lt_of_lt_of_le (other h) r.valid.bound⟩

theorem cut_eq {q : Operation} (h : q.eligible r) (eq : first r = q.second r) : cut r = q.gap r := by
  unfold gap Ring.gap
  rw [←eq,Ring.swap_self _ h.1]; rfl

theorem remove_storage (r : Request α) (a : first r < r.deq.len) (s : Side) :
    ((remove s).gap r).storage = ((remove s).done r).image.storage := r.valid.edge a s

theorem final_head (r : Request α) (q : Operation) (h : q.eligible r) :
    (q.done r).head = if q = .remove .front then (if wraps r then 0 else r.deq.head+1) else r.deq.head := by
  rcases q with _ | (_ | _)
  · rfl
  · have := (indices h).1
    simpa [done,Ring.swapRemove,Ring.shortened,Ring.shift,wraps] using r.valid.next_head (by omega)
  · rfl
end Operation
abbrev Certificate (p : Checked) (proc : CheckedProc) (q : Operation) := ScalarCall false q.arity (q.spec (α:=UInt64)) p proc

structure Tags where
  first : Bool
  second : Bool
  same : Bool
  wraps : Bool
  deriving DecidableEq

def classify (q : Operation) (r : Request α) : Tags :=
  ⟨decide (first r < r.deq.len),decide (r.b.toNat < r.deq.len),decide (first r = q.second r),wraps r⟩
def Tags.ok (t : Tags) (q : Operation) := t.first && (q != .swap || t.second)
abbrev Input (α : Type) [Resident α] (q : Operation) := Sample (classify (α:=α) q)

namespace Input
theorem indexed (x : Input α q t) : decide (first x.val < x.val.deq.len) = t.first := congrArg Tags.first x.property
theorem another (x : Input α q t) : decide (x.val.b.toNat < x.val.deq.len) = t.second := congrArg Tags.second x.property
theorem same (x : Input α q t) : decide (first x.val = q.second x.val) = t.same := congrArg Tags.same x.property
theorem wraps (x : Input α q t) : Swap.wraps x.val = t.wraps := congrArg Tags.wraps x.property
theorem eligible (x : Input α q t) : q.eligible x.val ↔ t.ok q := by
  cases q <;> simp [Tags.ok,Operation.eligible,←x.indexed,←x.another]
end Input

end Swap

end Vive.Core.Reference.Library.WordDeque
