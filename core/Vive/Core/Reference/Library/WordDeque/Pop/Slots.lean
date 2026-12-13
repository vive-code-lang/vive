-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Pop.Model

/-! The physical edit removes one occupied slot. Only a front pop
    advances the packed head, wrapping it to zero at the final slot. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Pop
open Adapter

def wraps (v : Ring α) := decide (v.head+1 = v.cap)
inductive Case where | empty | live (wrap : Bool)
  deriving DecidableEq
def Case.ok : Case → Bool | .empty => false | .live _ => true
def classify (r : Request α) := if r.deq.len = 0 then Case.empty else .live (wraps r.deq)
abbrev Input (α : Type) [Resident α] := Sample (classify (α:=α))

theorem nz (x : Input α (.live b)) : x.val.deq.len ≠ 0 ∧ wraps x.val.deq = b := by
  have eq := x.property
  unfold classify at eq
  split at eq
  · contradiction
  · exact ⟨by assumption,Case.live.inj eq⟩
theorem zero (x : Input α .empty) : x.val.deq.len = 0 := by
  have eq := x.property
  unfold classify at eq
  split at eq <;> first | assumption | contradiction

inductive Mark where | head | len | cap | last | sum | bucket | inc | item
  deriving DecidableEq
inductive Location where | source | target | item
  deriving DecidableEq
abbrev Slot := Symbol Mark (Payload Mark Location)
abbrev Frame := Structured Mark Location
def item (α : Type) [Resident α] : Slot := Resident.symbol α .item .item
def reg (n : Mark) : Slot := .word (.ref n)
def lit (n : UInt64) : Slot := .word (.lit n)
def contents (v : Payload Mark Location) : Holder → Slot
  | .deque => .object v | .iter => .object (.tuple [v])
def raw (storage : Location) (head : Number Mark) := Payload.tuple [.atom storage,.word head]
def source (k : Holder) := contents (raw .source (.ref .head)) k
def head (side : Side) (wrap : Bool) : Number Mark :=
  match side with | .back => .ref .head | .front => if wrap then .lit 0 else .ref .inc
def target (q : Operation) : Case → Slot
  | .empty => source q.kind
  | .live w => contents (raw .target (head q.side w)) q.kind

def values (q : Operation) (x : Input α s) : Env Mark Location where
  scalar
    | .item => Resident.number (x.val.deq.get (x.val.deq.endIndex q.side))
    | .head => x.val.deq.head.toUInt64 | .len => x.val.deq.len.toUInt64 | .cap => x.val.deq.cap.toUInt64
    | .last => x.val.deq.last.toUInt64 | .sum => (x.val.deq.head+x.val.deq.last).toUInt64
    | .bucket => (x.val.deq.pos x.val.deq.last).toUInt64 | .inc => (x.val.deq.head+1).toUInt64
  object
    | .source => x.val.deq.image.storage
    | .target => (x.val.deq.shortened q.side).image.storage
    | .item => Resident.value (x.val.deq.get (x.val.deq.endIndex q.side))
  policy := x.val.policy
  memory _ := x.val.mem

abbrev env (q : Operation) (x : Input α s) := (values q x).structured
theorem item_value (q : Operation) (x : Input α s) :
    (env q x).value (item α) = some (Resident.value (x.val.deq.get (x.val.deq.endIndex q.side))) :=
  Resident.rendered (values q x) _ rfl rfl

def pattern (α : Type) [Resident α] (q : Operation) (worker : Bool) (s : Case) : Pattern Mark (Payload Mark Location) where
  args := if worker then #[source q.kind,.vacant] else #[source q.kind,.vacant,.vacant]
  ok := !worker || s.ok
  out :=
    if worker then #[target q s,if s.ok then item α else .vacant]
    else #[target q s,lit (if s.ok then 0 else 1),if s.ok then item α else lit 0]

private theorem location (s : Side) (x : Input α (.live w)) :
    (x.val.deq.shortened s).head = if s = .back then x.val.deq.head else if w then 0 else x.val.deq.head+1 := by
  cases s
  · have size := (nz x).1
    have eq : decide (x.val.deq.head+1 = x.val.deq.cap) = w := (nz x).2
    have bound := x.val.valid.bound
    change x.val.deq.pos 1 = _
    rw [x.val.valid.next_head (by omega)]
    simp [←eq]
  · rfl

private theorem returns (q : Operation) (x : Input α s) :
    (env q x).value (target q s) = some (q.returned x.val) := by
  cases s with
  | empty =>
    simp only [Operation.returned,Operation.updated,Ring.pop,zero x,↓reduceIte]
    rcases q with ⟨_ | _,k⟩ <;> rfl
  | live w =>
    simp only [Operation.returned,Operation.updated,Ring.pop,(nz x).1,↓reduceIte,Holder.owner,Ring.owner,location q.side x]
    rcases q with ⟨_ | _,_ | _⟩ <;> cases w <;> rfl

theorem meaning (q : Operation) (w : Bool) (s : Case) (x : Input α s) :
    (pattern α q w s).eval (env q x) = q.spec w x.val := by
  have seen : q.observed x.val = if s.ok then some (x.val.deq.get (x.val.deq.endIndex q.side)) else none := by
    cases s with
    | empty => exact Ring.empty_observation (zero x) q.side
    | live b => exact Ring.live_observation (nz x).1 q.side
  simp only [Operation.spec,Operation.output,Request.extracted,Operation.rawOut,seen,←returns q x]
  cases s
  · rcases q with ⟨_ | _,side⟩ <;> cases w <;> rfl
  · simp only [Case.ok,↓reduceIte,Option.map,Option.getD]
    rw [←item_value q x]
    rcases q with ⟨_ | _,side⟩ <;> cases w <;> rfl

end Pop

end Vive.Core.Reference.Library.WordDeque
