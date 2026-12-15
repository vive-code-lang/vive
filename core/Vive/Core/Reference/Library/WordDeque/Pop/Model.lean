-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Ends
import Vive.Core.Reference.Library.WordDeque.Scalar
import Vive.Core.Reference.Library.Collection.Dense.Edit.Reply

/-! Endpoint removal uses the same ring representation in an ordinary
    deque and in the remaining deque of a consuming iterator. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Pop
open Adapter

inductive Holder where | deque | iter
  deriving DecidableEq
def Holder.wrap (v : Value) : Holder → Value | .deque => v | .iter => .record [v]
def Holder.owner (k : Holder) (v : Ring α) := k.wrap v.owner

structure Operation where
  kind : Holder
  side : Side
  deriving DecidableEq
namespace Operation
def owner (q : Operation) (r : Request α) := q.kind.owner r.deq
def updated (q : Operation) (r : Request α) := r.deq.pop q.side
def returned (q : Operation) (r : Request α) := q.kind.owner (q.updated r)
def observed (q : Operation) (r : Request α) := r.deq.observed q.side
def raw (q : Operation) (r : Request α) : Call :=
  let item := q.observed r
  ⟨#[some (q.owner r),none],r.mem,r.policy,0,item.isSome,
    #[some (q.returned r),item.map Resident.value],r.mem⟩
def spec (q : Operation) (f : Option Collection.Dense.Edit.Format) : Request α → Call :=
  match f with | none => q.raw | some form => form.returned ∘ q.raw

theorem valid (q : Operation) (r : Request α) : (q.updated r).Valid := r.valid.pop q.side
theorem no (q : Operation) (r : Request α) : q.observed r = none ↔ r.deq.len = 0 := by
  by_cases z : r.deq.len = 0
  · simp [observed,z,Ring.empty_observation z]
  · simp [observed,z,Ring.live_observation z]
end Operation

end Pop

end Vive.Core.Reference.Library.WordDeque
