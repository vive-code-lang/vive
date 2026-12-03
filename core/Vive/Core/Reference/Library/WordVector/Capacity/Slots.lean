-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Capacity.Model

/-! Classify capacity calls by the outcomes of their comparisons and
    the allocation decision. Raw calls return the decision as their exit. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Capacity
open Adapter

inductive Mark where | arg | len | cap | required | growth
  deriving DecidableEq
inductive State where | original | updated
  deriving DecidableEq

abbrev Frame := Template Mark State
abbrev Slot := Symbol Mark State
def reg (k : Mark) : Slot := .word (.ref k)
def lit (n : UInt64) : Slot := .word (.lit n)

structure Label where
  tests : Tests
  ok : Bool
  deriving DecidableEq

private def both (f : Bool → List Label) := f false ++ f true
def labels : List Label :=
  both fun a => both fun b => both fun c => both fun d => both fun ok => [⟨⟨a,b,c,d⟩,ok⟩]

theorem Label.covers (s : Label) : s ∈ labels := by
  rcases s with ⟨⟨_ | _,_ | _,_ | _,_ | _⟩,_ | _⟩ <;> decide

def Operation.label (q : Operation) (r : Request) : Label := ⟨q.tests r,(q.result r).ok⟩
abbrev Input (q : Operation) := Sample q.label
variable {q : Operation} {s : Label}

theorem Input.tests (x : Input q s) : q.tests x.val = s.tests := congrArg Label.tests x.property
theorem Input.ok (x : Input q s) : (q.result x.val).ok = s.ok := congrArg Label.ok x.property
theorem Input.route (x : Input q s) : q.route x.val = q.choose s.tests := congrArg q.choose x.tests

def env (x : Input q s) : Env Mark State where
  scalar
    | .arg => x.val.a | .len => x.val.vec.len.toUInt64 | .cap => x.val.vec.cap.toUInt64
    | .required => (required x.val).toUInt64 | .growth => (growth x.val.vec.cap).toUInt64
  object | .original => x.val.vec.owner | .updated => (q.result x.val).vec.owner
  policy := x.val.policy
  memory i := if i = 0 then x.val.mem else (q.result x.val).mem
  units := 0

private def frame (q : Operation) (raw : Bool) (v t out : Slot) : Frame :=
  if raw then q.params v (reg .arg) else q.arity.frame v (reg .arg) (reg .arg) t out

private def updated (q : Operation) (raw : Bool) (state : State) (ok : Bool) (final : Nat) : Pattern Mark State :=
  ⟨frame q raw (.object .original) .vacant .vacant,!raw || ok,
    frame q raw (.object state) (lit (if ok then 0 else 1)) (lit 0),final⟩

def pattern (q : Operation) (raw : Bool) (s : Label) :=
  match q.choose s.tests with
  | .reject => updated q raw .original false 0
  | .keep => updated q raw .original true 0
  | _ => updated q raw .updated s.ok 1

private theorem unchanged (x : Input q s) (h : q.result x.val = stay x.val ok) :
    (updated q raw .original ok 0).eval (env x) = q.spec raw x.val := by
  unfold Operation.spec
  rw [h]
  cases q <;> cases raw <;> cases ok <;> rfl

private theorem changed (x : Input q s) :
    (updated q raw .updated s.ok 1).eval (env x) = q.spec raw x.val := by
  rw [←x.ok]
  cases q <;> cases raw <;> rfl

theorem meaning (q : Operation) (raw : Bool) (s : Label) (x : Input q s) :
    (pattern q raw s).eval (env x) = q.spec raw x.val := by
  unfold pattern
  rw [←x.route]
  cases h : q.route x.val
  · apply unchanged; rw [Operation.result,h]; rfl
  · apply unchanged; rw [Operation.result,h]; rfl
  all_goals exact changed x

end Capacity

end Vive.Core.Reference.Library.WordVector
