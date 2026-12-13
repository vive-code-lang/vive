-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Insert.Travel
import Vive.Core.Reference.Library.WordDeque.Metrics

/-! When the ring needs growth, track the old storage separately.
    Otherwise the original backing is immediately the working
    backing. The result shape reflects the chosen logical end. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Insert
open Adapter

structure Label where
  valid : Bool
  full : Bool
  granted : Bool
  right : Bool
  zero : Bool
  deriving DecidableEq

def classify (r : Offer α) : Label :=
  ⟨decide (r.a.toNat ≤ r.deq.len),Reserve.full r.toRequest,(Reserve.grow r.toRequest).ok,
    decide (r.deq.len-r.a.toNat < r.a.toNat),decide ((current r).head = 0)⟩
def Label.can (s : Label) (q : Operation) := q != .insert || s.valid
def Label.ok (s : Label) (q : Operation) := s.can q && (!s.full || s.granted)
def Label.side (s : Label) : Operation → Side
  | .push side => side | .insert => if s.right then .back else .front
def Label.mem (s : Label) := if s.full then 1 else 0
abbrev Input (α : Type) [Resident α] := Sample (classify (α:=α))
variable {q : Operation} {s : Label}
namespace Input

theorem input (x : Input α s) : decide (x.val.a.toNat ≤ x.val.deq.len) = s.valid := congrArg Label.valid x.property
theorem full (x : Input α s) : Reserve.full x.val.toRequest = s.full := congrArg Label.full x.property
theorem right (x : Input α s) : decide (x.val.deq.len-x.val.a.toNat < x.val.a.toNat) = s.right := congrArg Label.right x.property
theorem grant (x : Input α s) : (Reserve.grow x.val.toRequest).ok = s.granted := congrArg Label.granted x.property
theorem zero (x : Input α s) : decide ((current x.val).head = 0) = s.zero := congrArg Label.zero x.property
theorem side (q : Operation) (x : Input α s) : s.side q = q.side x.val := by cases q <;> simp [Label.side,Operation.side,←x.right]
theorem checked (x : Input α s) (q : Operation) : q.valid x.val ↔ s.can q := by
  cases q <;> simp [Operation.valid,Operation.index,Label.can,←x.input,Ring.hole_le]
theorem raw (x : Input α s) (h : ¬s.full) : Reserve.room x.val.toRequest = Reserve.stay x.val.toRequest true := by
  rw [Reserve.room,if_neg (fun t => h (x.full.symm.trans t))]
theorem grown (x : Input α s) (h : s.full) : Reserve.room x.val.toRequest = Reserve.grow x.val.toRequest := if_pos (x.full.trans h)
theorem acquired (x : Input α s) : (Reserve.room x.val.toRequest).ok = (!s.full || s.granted) := by
  by_cases h : s.full
  · rw [x.grown h,x.grant,h]; rfl
  · rw [x.raw h,Bool.eq_false_iff.mpr h]; rfl
theorem accept (x : Input α s) (q : Operation) : q.accepted x.val ↔ s.ok q := by
  simp [Operation.accepted,x.checked,x.acquired,Label.ok]
end Input

inductive Mark where
  | a | len | oldHead | oldCap | head | cap | prior | sum | tail | reverse | remaining | target | item
  deriving DecidableEq
inductive State where | original | usable | shifted | filled | item
  deriving DecidableEq
abbrev Frame := Structured Mark State
abbrev Slot := Symbol Mark (Payload Mark State)
def item (α : Type) [Resident α] : Slot := Resident.symbol α .item .item
def reg (k : Mark) : Slot := .word (.ref k)
def lit (n : UInt64) : Slot := .word (.lit n)
def atom (k : State) : Slot := .object (.atom k)
def packed (k : State) (i : Mark) : Slot := .object (.tuple [.atom k,.word (.ref i)])

def values (q : Operation) (x : Input α s) : Env Mark State where
  scalar
    | .item => Resident.number x.val.item
    | .a => x.val.a | .len => x.val.deq.len.toUInt64
    | .oldHead => x.val.deq.head.toUInt64 | .oldCap => x.val.deq.cap.toUInt64
    | .head => (current x.val).head.toUInt64 | .cap => (current x.val).cap.toUInt64 | .prior => (current x.val).prior.toUInt64
    | .sum => ((current x.val).head+x.val.deq.len).toUInt64 | .tail => (Operation.tailPos x.val).toUInt64
    | .reverse => ((current x.val).cap-1).toUInt64 | .remaining => (x.val.deq.len-x.val.a.toNat).toUInt64
    | .target => (q.offset x.val).toUInt64
  object
    | .original => x.val.deq.image.storage | .usable => (current x.val).image.storage
    | .shifted => (q.hole x.val).storage | .filled => (q.output x.val).image.storage
    | .item => Resident.value x.val.item
  policy := x.val.policy
  memory m := if m = 0 then x.val.mem else (Reserve.room x.val.toRequest).mem
  units := q.units x.val

abbrev env (q : Operation) (x : Input α s) := (values q x).structured
theorem item_value (q : Operation) (x : Input α s) :
    (env q x).value (item α) = some (Resident.value x.val.item) :=
  Resident.rendered (values q x) _ rfl rfl

def src (s : Label) := if s.full then State.original else .usable
def head (s : Label) := if s.full then Mark.oldHead else .head
def cap (s : Label) := if s.full then Mark.oldCap else .cap
def initial (s : Label) := packed (src s) (head s)
def usable := packed .usable .head
def fills (s : Side) := packed .filled (if s = .front then .prior else .head)
def final (q : Operation) (s : Label) := if s.can q then if s.ok q then fills (s.side q) else usable else initial s

theorem store (x : Input α s) : (values q x).object (src s) = x.val.deq.image.storage := by
  unfold src; split
  · rfl
  · rename_i no; change (current x.val).image.storage = _; rw [current,x.raw no]; rfl
theorem capacity (x : Input α s) : (values q x).scalar (cap s) = x.val.deq.cap.toUInt64 := by
  unfold cap; split
  · rfl
  · rename_i no; change (current x.val).cap.toUInt64 = _; rw [current,x.raw no]; rfl

def metrics (q : Operation) (s : Label) : Image.Metrics (values (α:=α) q (s := s)) (src s) α :=
  ⟨fun x => x.val.deq.image,.ref .len,.ref (cap s),store,fun _ => rfl,capacity⟩

theorem source (x : Input α s) : (env q x).value (initial s) = some x.val.deq.owner := by
  by_cases h : s.full
  · simp only [initial,src,head,if_pos h]; rfl
  · simp only [initial,src,head,if_neg h]
    change some (current x.val).owner = _; rw [current,x.raw h]; rfl

theorem acquired (x : Input α s) : (env q x).memory s.mem = (Reserve.room x.val.toRequest).mem := by
  by_cases h : s.full
  · rw [Label.mem,if_pos h]; rfl
  · rw [Label.mem,if_neg h,x.raw h]; rfl

private theorem placed (x : Input α s) : (env q x).value (fills (s.side q)) = some (q.output x.val).owner := by
  unfold Ring.owner
  rw [q.output_head,←x.side q]
  cases s.side q <;> rfl

private theorem dest (x : Input α s) : (env q x).value (final q s) = some (q.result x.val).deq.owner := by
  by_cases h : s.can q
  · have can := (x.checked q).mpr h
    by_cases ok : s.ok q
    · rw [final,if_pos h,if_pos ok,q.published ((x.accept q).mpr ok)]
      exact placed x
    · have no : ¬ (Reserve.room x.val.toRequest).ok := fun t => ok ((x.accept q).mp ⟨can,t⟩)
      simp only [final,Operation.result,if_pos h,if_pos can,if_neg ok,if_neg no]; rfl
  · rw [final,if_neg h,Operation.result,if_neg (mt (x.checked q).mp h)]
    exact source x

private def frame (α : Type) [Resident α] (q : Operation) (v a b : Slot) := q.frame v (reg .a) (item α) a b
def pattern (α : Type) [Resident α] (q : Operation) (s : Label) : Pattern Mark (Payload Mark State) where
  args := frame α q (initial s) .vacant .vacant
  ok := true
  out := frame α q (final q s) (lit (if s.ok q then 0 else 1)) (lit 0)
  final := if s.can q then s.mem else 0

theorem meaning (q : Operation) (s : Label) (x : Input α s) :
    (pattern α q s).eval (env q x) = q.spec x.val := by
  have ok := (q.ok x.val).trans (x.accept q)
  have mem : (env q x).memory (if s.can q then s.mem else 0) = (q.result x.val).mem := by
    unfold Operation.result
    simp only [x.checked q]
    split
    · split <;> exact acquired x
    · rfl
  simp only [pattern,Pattern.eval,Operation.spec,ok,mem,←item_value q x,
    ←source (q := q) x,←dest (q := q) x]
  cases s.ok q <;> cases q <;> rfl

end Insert

end Vive.Core.Reference.Library.WordDeque
