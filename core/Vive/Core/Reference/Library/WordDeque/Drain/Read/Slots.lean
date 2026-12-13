-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Model

/-! A successful endpoint step changes precisely the backing and
    the chosen unread endpoint. Exhaustion returns the original
    cursor, including for an initially empty selected range. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain
open Adapter

namespace Read
def classify (x : Context α) := decide x.d.active
abbrev Input (α : Type) [Resident α] := Sample (classify (α:=α))
theorem live (x : Input α true) : x.val.d.active := of_decide_eq_true x.property
theorem done (x : Input α false) : ¬x.val.d.active := of_decide_eq_false x.property
inductive Mark where | head | first | stop | front | back | inc | dec | cap | count | size | sum | pos | word
  deriving DecidableEq
inductive State where | old | next | item
  deriving DecidableEq
abbrev Part := Payload Mark State
abbrev Slot := Symbol Mark Part
abbrev Frame := Structured Mark State
def lit (n : UInt64) : Slot := .word (.lit n)
def reg (k : Mark) : Slot := .word (.ref k)
def obj (q : State) : Slot := .object (.atom q)
def item (α : Type) [Resident α] : Slot := Resident.symbol α .word .item
def field (k : Mark) : Part := .word (.ref k)
def drain (s : State) (p q : Mark) : Part := .tuple [.atom s,field .head,field .first,field .stop,field p,field q]
def owner : Slot := .object (drain .old .front .back)
def view : Slot := .object (.ref (drain .old .front .back))
def updated : Side → Slot | .front => .object (drain .next .inc .back) | .back => .object (drain .next .front .dec)
def index : Side → Mark | .front => .front | .back => .dec

def values (s : Side) (x : Input α b) : Env Mark State :=
  let d := x.val.d
  {scalar
    | .head => d.v.head.toUInt64 | .cap => d.v.cap.toUInt64 | .count => d.count.toUInt64
    | .size => d.left.toUInt64 | .word => Resident.number (d.itemAt s)
    | .first => d.selected.first.toUInt64 | .stop => d.selected.stop.toUInt64
    | .front => d.unread.first.toUInt64 | .back => d.unread.stop.toUInt64
    | .inc => (d.unread.first+1).toUInt64 | .dec => (d.unread.stop-1).toUInt64
    | .sum => (d.v.head+d.pos s).toUInt64 | .pos => (d.v.pos (d.pos s)).toUInt64
   object
    | .old => d.image.storage
    | .next => (d.next s).image.storage
    | .item => Resident.value (d.itemAt s)
   policy := x.val.policy
   memory _ := x.val.mem}
abbrev env (s : Side) (b : Bool) := World.structured (values (α:=α) (b:=b) s)
def metrics (s : Side) (b : Bool) : Image.Metrics (values (α:=α) s (b:=b)) .old α :=
  ⟨fun x => x.val.d.image,.ref .count,.ref .cap,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem rendered (s : Side) (x : Input α b) :
    (env s b x).value (item α) = some (Resident.value (x.val.d.itemAt s)) :=
  Resident.rendered (values s x) _ rfl rfl

theorem after (x : Input α true) (s : Side) : (env s true x).value (updated s) = some (x.val.d.next s).owner := by
  have ok : x.val.d.unread.first < x.val.d.unread.stop := live x
  have a : (x.val.d.next .front).unread = {x.val.d.unread with first := x.val.d.unread.first+1} := if_pos ok
  have b : (x.val.d.next .back).unread = {x.val.d.unread with stop := x.val.d.unread.stop-1} := if_pos ok
  rw [Cursor.owner]; cases s
  · rw [a]; rfl
  · rw [b]; rfl

def lenPattern : Pattern Mark Part := ⟨#[view,.vacant,.vacant],true,#[view,lit 0,reg .size],0⟩
def pattern (α : Type) [Resident α] (s : Side) (raw b : Bool) : Pattern Mark Part :=
  let result := if b then item α else if raw then .vacant else lit 0
  let v := if b then updated s else owner
  if raw then ⟨#[owner,.vacant],b,#[v,result],0⟩ else
    ⟨#[owner,.vacant,.vacant],true,#[v,lit (if b then 0 else 1),result],0⟩
def spec (s : Side) (raw : Bool) : Context α → Call := if raw then advanceRaw s else advance s
theorem meaning (s : Side) (raw b : Bool) (x : Input α b) : (pattern α s raw b).eval (env s b x) = spec s raw x.val := by
  cases b
  · obtain ⟨_,obs,same⟩ := x.val.valid.exhausted (done x) s
    cases raw <;> simp only [spec,Bool.false_eq_true,↓reduceIte,advanceRaw,advance,same,obs] <;> rfl
  · have obs := x.val.valid.read (live x) s
    cases raw <;> simp only [spec,Bool.false_eq_true,↓reduceIte,advanceRaw,advance,obs,←after x s,
      Option.map,Option.getD,Option.isSome] <;> rw [←rendered s x] <;> rfl
end Read

end Drain

end Vive.Core.Reference.Library.WordDeque
