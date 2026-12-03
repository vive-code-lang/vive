-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Pop.Model

/-! The physical edit removes one occupied slot. Only a front pop
    advances the packed head, wrapping it to zero at the final slot. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Pop
open Adapter

def wraps (v : Ring) := decide (v.head+1 = v.cap)
inductive Case where | empty | live (wrap : Bool)
  deriving DecidableEq
def Case.ok : Case → Bool | .empty => false | .live _ => true
def classify (r : Request) := if r.deq.len = 0 then Case.empty else .live (wraps r.deq)
abbrev Input := Sample classify

theorem nz (x : Input (.live b)) : x.val.deq.len ≠ 0 ∧ wraps x.val.deq = b := by
  have eq := x.property
  unfold classify at eq
  split at eq
  · contradiction
  · exact ⟨by assumption,Case.live.inj eq⟩
theorem zero (x : Input .empty) : x.val.deq.len = 0 := by
  have eq := x.property
  unfold classify at eq
  split at eq <;> first | assumption | contradiction

inductive Mark where | head | len | cap | last | sum | bucket | inc | word
  deriving DecidableEq
abbrev Slot := Symbol Mark (Payload Mark Bool)
abbrev Frame := Structured Mark Bool
def reg (n : Mark) : Slot := .word (.ref n)
def lit (n : UInt64) : Slot := .word (.lit n)
def contents (v : Payload Mark Bool) : Holder → Slot
  | .deque => .object v | .iter => .object (.tuple [v])
def raw (target : Bool) (head : Number Mark) := Payload.tuple [.atom target,.word head]
def source (k : Holder) := contents (raw false (.ref .head)) k
def head (side : Side) (wrap : Bool) : Number Mark :=
  match side with | .back => .ref .head | .front => if wrap then .lit 0 else .ref .inc
def target (q : Operation) : Case → Slot
  | .empty => source q.kind
  | .live w => contents (raw true (head q.side w)) q.kind

def values (q : Operation) (x : Input s) : Env Mark Bool where
  scalar
    | .head => x.val.deq.head.toUInt64 | .len => x.val.deq.len.toUInt64 | .cap => x.val.deq.cap.toUInt64
    | .last => x.val.deq.last.toUInt64 | .sum => (x.val.deq.head+x.val.deq.last).toUInt64
    | .bucket => (x.val.deq.pos x.val.deq.last).toUInt64 | .inc => (x.val.deq.head+1).toUInt64
    | .word => x.val.deq.get (x.val.deq.endIndex q.side)
  object v := if v then (x.val.deq.shortened q.side).image.storage else x.val.deq.image.storage
  policy := x.val.policy
  memory _ := x.val.mem

abbrev env (q : Operation) (x : Input s) := (values q x).structured

def pattern (q : Operation) (worker : Bool) (s : Case) : Pattern Mark (Payload Mark Bool) where
  args := if worker then #[source q.kind,.vacant] else #[source q.kind,.vacant,.vacant]
  ok := !worker || s.ok
  out :=
    if worker then #[target q s,if s.ok then reg .word else .vacant]
    else #[target q s,lit (if s.ok then 0 else 1),if s.ok then reg .word else lit 0]

private theorem location (s : Side) (x : Input (.live w)) :
    (x.val.deq.shortened s).head = if s = .back then x.val.deq.head else if w then 0 else x.val.deq.head+1 := by
  cases s
  · have size := (nz x).1
    have eq : decide (x.val.deq.head+1 = x.val.deq.cap) = w := (nz x).2
    have bound := x.val.valid.bound
    change x.val.deq.pos 1 = _
    rw [x.val.valid.next_head (by omega)]
    simp [←eq]
  · rfl

private theorem returns (q : Operation) (x : Input s) :
    (env q x).value (target q s) = some (q.returned x.val) := by
  cases s with
  | empty =>
    simp only [Operation.returned,Operation.updated,Ring.pop,zero x,↓reduceIte]
    rcases q with ⟨_ | _,k⟩ <;> rfl
  | live w =>
    simp only [Operation.returned,Operation.updated,Ring.pop,(nz x).1,↓reduceIte,Holder.owner,Ring.owner,location q.side x]
    rcases q with ⟨_ | _,_ | _⟩ <;> cases w <;> rfl

theorem meaning (q : Operation) (w : Bool) (s : Case) (x : Input s) :
    (pattern q w s).eval (env q x) = q.spec w x.val := by
  have seen : q.observed x.val = if s.ok then some (x.val.deq.get (x.val.deq.endIndex q.side)) else none := by
    cases s with
    | empty => exact Ring.empty_observation (zero x) q.side
    | live b => exact Ring.live_observation (nz x).1 q.side
  simp only [Operation.spec,Operation.output,Operation.rawOut,seen,←returns q x]
  rcases q with ⟨_ | _,side⟩ <;> cases s <;> cases w <;> rfl

end Pop

end Vive.Core.Reference.Library.WordDeque
