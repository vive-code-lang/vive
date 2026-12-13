-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Remove.Model

/-! The removed item stays in a private output while the hole crosses
    the shorter surviving side. The input index remains a snapshot. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Remove
open Adapter

structure Case where
  found : Bool
  back : Bool
  wrap : Bool
  deriving DecidableEq
def classify (r : Request α) : Case :=
  ⟨decide (active r),decide (remaining r < index r),decide (r.deq.head+1 = r.deq.cap)⟩
abbrev Input (α : Type) [Resident α] := Sample (classify (α:=α))

theorem found (x : Input α s) : decide (active x.val) = s.found := congrArg Case.found x.property
theorem more (x : Input α s) (ok : s.found) : active x.val := of_decide_eq_true ((found x).trans ok)
theorem back (x : Input α s) : decide (remaining x.val < index x.val) = s.back := congrArg Case.back x.property
theorem wraps (x : Input α s) : decide (x.val.deq.head+1 = x.val.deq.cap) = s.wrap := congrArg Case.wrap x.property
theorem next (x : Input α s) : side x.val = if s.back then .back else .front := by simp [side,←back x]

inductive Mark where | input | head | len | cap | sum | bucket | last | distance | rem | reverse | inc | item
  deriving DecidableEq
inductive State where | original | hole | shifted | item
  deriving DecidableEq
abbrev Frame := Structured Mark State
abbrev Slot := Symbol Mark (Payload Mark State)
def item (α : Type) [Resident α] : Slot := Resident.symbol α .item .item
def reg (k : Mark) : Slot := .word (.ref k)
def lit (n : UInt64) : Slot := .word (.lit n)
def obj (k : State) : Slot := .object (.atom k)
def pack (v : State) (p : Number Mark) : Slot := .object (.tuple [.atom v,.word p])
def origin := pack .original (.ref .head)
def target (s : Case) := pack .shifted (if s.back then .ref .head else if s.wrap then .lit 0 else .ref .inc)
def dist (r : Request α) := r.deq.len-index r

def values (x : Input α s) : Env Mark State where
  scalar
    | .item => Resident.number (selected x.val)
    | .input => x.val.a
    | .head => x.val.deq.head.toUInt64 | .len => x.val.deq.len.toUInt64 | .cap => x.val.deq.cap.toUInt64
    | .sum => (x.val.deq.head+index x.val).toUInt64
    | .bucket => (bucket x.val).toUInt64 | .last => (end_ x.val).toUInt64
    | .distance => (dist x.val).toUInt64 | .rem => (remaining x.val).toUInt64
    | .reverse => (x.val.deq.cap-1).toUInt64 | .inc => (x.val.deq.head+1).toUInt64
  object
    | .original => x.val.deq.image.storage | .hole => (hole x.val).storage | .shifted => (shifted x.val).image.storage
    | .item => Resident.value (selected x.val)
  policy := x.val.policy
  memory _ := x.val.mem
  units := units x.val
abbrev env (x : Input α s) := (values x).structured
theorem item_value (x : Input α s) :
    (env x).value (item α) = some (Resident.value (selected x.val)) :=
  Resident.rendered (values x) _ rfl rfl

def metrics : Image.Metrics (values (α:=α) (s := s)) .original α :=
  ⟨fun x => x.val.deq.image,.ref .len,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

private theorem location (x : Input α s) (h : active x.val) :
    (shifted x.val).head = if s.back then x.val.deq.head else if s.wrap then 0 else x.val.deq.head+1 := by
  rw [shifted,next x]
  cases s.back
  · change x.val.deq.pos 1 = _
    rw [x.val.valid.next_head (capacity h)]
    simp [←wraps x]
  · rfl

private theorem receiver (x : Input α s) (h : active x.val) :
    (env x).value (target s) = some (shifted x.val).owner := by
  rw [Ring.owner,location x h]
  unfold target
  cases s.back <;> cases s.wrap <;> rfl

def pattern (α : Type) [Resident α] (s : Case) : Pattern Mark (Payload Mark State) where
  args := #[origin,reg .input,.vacant,.vacant]
  ok := true
  out := if s.found then #[target s,reg .input,lit 0,item α] else #[origin,reg .input,lit 1,lit 0]

theorem meaning (s : Case) (x : Input α s) : (pattern α s).eval (env x) = spec x.val := by
  unfold pattern spec result observed
  cases h : s.found
  · have invalid := of_decide_eq_false ((found x).trans h)
    rw [if_neg invalid,getElem?_neg x.val.deq.items (index x.val) invalid]
    rfl
  · have ok := more x h
    rw [if_pos ok,Ring.get_eq ok,Request.extracted,←receiver x ok]
    simp only [Option.map,Option.getD]
    rw [show x.val.deq.get (index x.val) = selected x.val from rfl,←item_value x]
    rfl

end Remove

end Vive.Core.Reference.Library.WordDeque
