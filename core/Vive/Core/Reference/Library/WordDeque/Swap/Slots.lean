-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Swap.Model

/-! The selected edit can return after removing one resident, moving the
    other resident, or replacing both. Relate each physical stopping
    point to the logical exchange and optional endpoint removal. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Swap
open Adapter

inductive Mark where | head | cap | len | a | b | sumA | sumB | left | right | inc | word
  deriving DecidableEq
inductive State where | raw | taken | gap | full | item
  deriving DecidableEq
abbrev Slot := Symbol Mark (Payload Mark State)
abbrev Frame := Structured Mark State
def obj (v : State) : Slot := .object (.atom v)
def item (α : Type) [Resident α] : Slot := Resident.symbol α .word .item
def reg (n : Mark) : Slot := .word (.ref n)
def lit (n : UInt64) : Slot := .word (.lit n)
def packed (v : State) (p : Number Mark) : Slot := .object (.tuple [.atom v,.word p])
def origin := packed .raw (.ref .head)
def endpoint (q : Operation) := if q = .remove .front then Mark.head else .right

def where_ (q : Operation) (s : Tags) :=
  if q = .swap then if s.same then State.raw else .full else if s.same then .taken else .gap
def head (q : Operation) (s : Tags) : Number Mark :=
  if q = .remove .front then if s.wraps then .lit 0 else .ref .inc else .ref .head
def updated (q : Operation) (s : Tags) := if s.ok q then packed (where_ q s) (head q s) else origin

variable {q : Operation} {t : Tags}
def values (x : Input α q t) : Env Mark State where
  scalar
    | .head => x.val.deq.head.toUInt64 | .cap => x.val.deq.cap.toUInt64 | .len => x.val.deq.len.toUInt64
    | .a => x.val.a | .b => if q = .swap then x.val.b else (q.second x.val).toUInt64
    | .sumA => (x.val.deq.head+first x.val).toUInt64 | .sumB => (x.val.deq.head+q.second x.val).toUInt64
    | .left => (bucket x.val).toUInt64 | .right => (q.endpoint x.val).toUInt64
    | .inc => (x.val.deq.head+1).toUInt64 | .word => Resident.number (selected x.val)
  object
    | .item => Resident.value (selected x.val)
    | .raw => x.val.deq.image.storage
    | .taken => (cut x.val).storage
    | .gap => (q.gap x.val).storage
    | .full => (q.exchanged x.val).image.storage
  policy := x.val.policy
  memory _ := x.val.mem
abbrev env (x : Input α q t) := (values x).structured

theorem rendered (x : Input α q t) : (env x).value (item α) = some (Resident.value (selected x.val)) :=
  Resident.rendered (values x) _ rfl rfl

theorem second (x : Input α q t) : (env x).scalar .b = (q.second x.val).toUInt64 := by
  cases q
  · change x.val.b = x.val.b.toNat.toUInt64; simp
  · rfl

theorem right (x : Input α q t) : (env x).scalar (endpoint q) = (q.endpoint x.val).toUInt64 := by
  rcases q with _ | (_ | _)
  · rfl
  · exact congrArg Nat.toUInt64 x.val.valid.pos_zero.symm
  · rfl

private theorem location (x : Input α q t) (h : q.eligible x.val) :
    (values x).number (head q t) = (q.done x.val).head.toUInt64 := by
  rw [q.final_head _ h,x.wraps]
  unfold head
  by_cases k : q = .remove .front
  · cases t.wraps <;> simp only [k,↓reduceIte] <;> rfl
  · simp only [k,↓reduceIte]; rfl

private theorem storage (x : Input α q t) (h : q.eligible x.val) :
    (values x).object (where_ q t) = (q.done x.val).image.storage := by
  have eq : t.same = true ↔ first x.val = q.second x.val := by rw [←x.same]; simp
  unfold where_
  cases q with
  | swap =>
    simp only [↓reduceIte]
    split
    · rename_i same
      change x.val.deq.image.storage = (x.val.deq.swap _ _).image.storage
      rw [←eq.mp same,Ring.swap_self _ h.1]
    · rfl
  | remove s =>
    rw [if_neg (by simp)]
    rw [←Operation.remove_storage x.val h.1 s]
    split
    · rename_i same
      exact congrArg Image.storage (Operation.cut_eq h (eq.mp same))
    · rfl

private theorem owner (x : Input α q t) : (env x).value (updated q t) = some (q.output x.val).owner := by
  unfold updated Operation.output
  simp only [←x.eligible]
  split
  · rename_i h
    change some (Value.record [(values x).object _,.word ((values x).number _)]) = _
    rw [storage x h,location x h]; rfl
  · rfl

private def frame (q : Operation) (v a b : Slot) := q.arity.frame v (reg .a) (reg .b) a b
def pattern (α : Type) [Resident α] (q : Operation) (t : Tags) : Pattern Mark (Payload Mark State) where
  args := frame q origin .vacant .vacant
  ok := true
  out := frame q (updated q t) (lit (if t.ok q then 0 else 1))
    (if t.ok q ∧ q ≠ .swap then item α else lit 0)

theorem meaning (q : Operation) (s : Tags) (x : Input α q s) :
    (pattern α q s).eval (env x) = q.spec x.val := by
  simp only [Operation.spec,Operation.observed,x.eligible,pattern,←owner x]
  cases s.ok q <;> cases q <;> try rfl
  simp only [Operation.value,↓reduceIte,reduceCtorEq,Option.getD_some,Option.isSome_some]
  rw [←rendered x]; rfl

end Swap

end Vive.Core.Reference.Library.WordDeque
