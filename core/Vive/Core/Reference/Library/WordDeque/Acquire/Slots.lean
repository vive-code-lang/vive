-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Acquire.Model

/-! The producer and its scoped observer share the range preflight.
    A valid range receives the wrapped start and exact remaining length. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Acquire
open Adapter

inductive Mark where | head | cap | len | first | stop | sum | pos | count
  deriving DecidableEq
abbrev Slot := Symbol Mark (Payload Mark Unit)
abbrev Frame := Structured Mark Unit
def view : Slot := .object (.ref (.tuple [.atom (),.word (.ref .head)]))
def reg (n : Mark) : Slot := .word (.ref n)
def lit (n : UInt64) : Slot := .word (.lit n)

def count : Operation → Mark | .iter => .len | .range => .count
def pos : Operation → Mark | .iter => .head | .range => .pos
def token (q : Operation) : Payload Mark Unit :=
  .tuple [.word (.ref (pos q)),.word (.ref .cap),.word (.ref (count q))]

structure Case where
  ordered : Bool
  inside : Bool
  deriving DecidableEq
def classify (r : Request α) : Case := ⟨decide (r.a.toNat ≤ r.b.toNat),decide (r.b.toNat ≤ r.deq.len)⟩
abbrev Input (α : Type) [Resident α] := Sample (classify (α:=α))
def Case.ok (s : Case) (q : Operation) := q == .iter || (s.ordered && s.inside)

theorem eligible (x : Input α s) (q : Operation) : q.valid x.val ↔ s.ok q := by
  have a : decide (x.val.a.toNat ≤ x.val.b.toNat) = s.ordered := congrArg Case.ordered x.property
  have b : decide (x.val.b.toNat ≤ x.val.deq.len) = s.inside := congrArg Case.inside x.property
  cases q <;> simp [Operation.valid,Operation.window,Window.whole,Case.ok,←a,←b]

def values (x : Input α s) : Env Mark Unit where
  scalar
    | .head => x.val.deq.head.toUInt64 | .cap => x.val.deq.cap.toUInt64 | .len => x.val.deq.len.toUInt64
    | .first => x.val.a | .stop => x.val.b
    | .sum => (x.val.deq.head+x.val.a.toNat).toUInt64
    | .pos => (x.val.deq.pos x.val.a.toNat).toUInt64
    | .count => (x.val.b.toNat-x.val.a.toNat).toUInt64
  object _ := x.val.deq.image.storage
  policy := x.val.policy
  memory _ := x.val.mem
abbrev env (x : Input α s) := (values x).structured

theorem role (x : Input α s) (q : Operation) : (env x).object (token q) = (q.window x.val).token x.val.deq := by
  cases q
  · unfold Window.token Operation.window Window.whole
    rw [x.val.valid.pos_zero]; rfl
  · rfl

def args (q : Operation) (raw : Bool) : Frame :=
  if raw then q.params view (reg .first) (reg .stop) .vacant
  else q.arity.frame view (reg .first) (reg .stop) .vacant .vacant

def pattern (q : Operation) (raw : Bool) (s : Case) : Pattern Mark (Payload Mark Unit) where
  args := args q raw
  ok := !raw || s.ok q
  out :=
    if raw then q.params view (reg .first) (reg .stop) (if s.ok q then .object (token q) else .vacant)
    else q.arity.frame view (reg .first) (reg .stop) (lit (if s.ok q then 0 else 1))
      (if s.ok q then reg (count q) else lit 0)

theorem meaning (q : Operation) (raw : Bool) (s : Case) (x : Input α s) :
    (pattern q raw s).eval (env x) = q.spec raw x.val := by
  simp only [Operation.spec,Operation.seen,Operation.out,Operation.result,Operation.role,eligible x q,pattern]
  cases h : s.ok q
  · cases q <;> cases raw <;> rfl
  · simp only [↓reduceIte,Option.map,←role x q]
    cases q <;> cases raw <;> rfl

end Acquire

end Vive.Core.Reference.Library.WordDeque
