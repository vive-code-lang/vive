-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Resize.Worker

/-! The public clear operation invokes truncation at zero and
    resets the head. The other methods forward the original target
    and, for resize, the item to repeat. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Resize
open Adapter

inductive Operation where | truncate | clear | resize
  deriving DecidableEq
namespace Operation
def all : List Operation := [.truncate,.clear,.resize]
def name : Operation → String | .truncate => "truncate" | .clear => "clear" | .resize => "resize"
def arity : Operation → Arity | .truncate => .one | .clear => .zero | .resize => .two
def kind : Operation → Kind | .resize => .resize | _ => .cut
def input (q : Operation) (r : Offer α) := if q = .clear then {r with a := 0} else r
def after (q : Operation) (r : Offer α) := q.kind.result (q.input r)
def result (q : Operation) (r : Offer α) :=
  let o := q.after r
  if q = .clear then {o with deq := ⟨r.deq.cap,0,[]⟩} else o
def work (q : Operation) (r : Offer α) := q.kind.work (q.input r)
def spec (q : Operation) (r : Offer α) : Adapter.Call :=
  let o := q.result r
  let frame := fun (v : Ring α) => q.arity.frame (some v.owner) (word r.a) (some (Resident.value r.item))
  ⟨frame r.deq none none,r.mem,r.policy,q.work r,true,frame o.deq (word (if o.ok then 0 else 1)) (word 0),o.mem⟩

theorem properties (q : Operation) (r : Offer α) :
    let o := q.result r
    o.deq.Valid ∧
    (if o.ok then o.deq.items = (match q with
      | .truncate => r.deq.items.take (target r) | .clear => [] | .resize => resized r)
     else o.deq = r.deq ∧ o.mem.held = r.mem.held) := by
  cases q
  · change (Kind.cut.result r).deq.Valid ∧ (if (Kind.cut.result r).ok then _ else _)
    simp only [result,after,kind,input,reduceCtorEq,↓reduceIte,Resize.truncate,prefixState]
    exact ⟨r.valid.retain _,rfl⟩
  · exact ⟨⟨r.valid.fits,(Ring.Valid.empty r.valid.fits).head,Nat.zero_le _⟩,rfl⟩
  · change (Kind.resize.result r).deq.Valid ∧ (if (Kind.resize.result r).ok then
      (Kind.resize.result r).deq.items = resized r else (Kind.resize.result r).deq = r.deq ∧ (Kind.resize.result r).mem.held = r.mem.held)
    cases h : (Kind.resize.result r).ok
    · obtain ⟨_,_,eq,mem,held⟩ := failure h
      simp [eq,mem,held,r.valid]
    · exact ⟨(success h).1,(success h).2.1⟩
end Operation

abbrev Certificate (p : Checked) (proc : CheckedProc) (q : Operation) := ScalarCall false q.arity (q.spec (α:=UInt64)) p proc

namespace Public
private def accepted (q : Operation) (r : Offer α) := (q.after r).ok
private def flag (q : Operation) (b : Bool) := if q = .resize then b else true
private abbrev Input (α : Type) [Resident α] (q : Operation) (b : Bool) := Sample (accepted (α:=α) q) b
private theorem status (x : Input α q b) : (q.after x.val).ok = flag q b := by
  cases q
  · simp [Operation.after,Operation.kind,truncate,prefixState,flag]
  · simp [Operation.after,Operation.kind,truncate,prefixState,flag]
  · exact x.property

private def values (x : Input α q b) : Env Mark State where
  scalar
    | .oldHead => x.val.deq.head.toUInt64
    | .head => (q.after x.val).deq.head.toUInt64
    | .target => x.val.a | .value => Resident.number x.val.item
    | _ => 0
  object
    | .value => Resident.value x.val.item
    | .original => x.val.deq.image.storage
    | _ => (q.after x.val).deq.image.storage
  memory i := if i = 0 then x.val.mem else (q.after x.val).mem
  policy := x.val.policy
  units := q.work x.val
private abbrev env (q : Operation) (b : Bool) := World.structured (values (α:=α) (q := q) (b := b))
private theorem seed_value (x : Input α q b) :
    (env q b x).value (seed α) = some (Resident.value x.val.item) :=
  Resident.rendered (values x) _ rfl rfl
private def zero : Slot := .word (.lit 0)
private def cleared : Slot := .object (.tuple [.atom .next,.word (.lit 0)])
private def raw (α : Type) [Resident α] (q : Operation) (t : State) : Frame := if q = .clear then #[pack t,zero] else args α q.kind t
private def pattern (α : Type) [Resident α] (q : Operation) (b : Bool) : Pattern Mark (Payload Mark State) where
  args := q.arity.frame (pack .original) (reg .target) (seed α) .vacant .vacant
  ok := true
  out := q.arity.frame (if q = .clear then cleared else pack .next) (reg .target) (seed α)
    (.word (.lit (if flag q b then 0 else 1))) zero
  final := 1

private theorem meaning (q : Operation) (b : Bool) (x : Input α q b) :
    (pattern α q b).eval (env q b x) = q.spec x.val := by
  cases q
  · unfold Operation.spec; dsimp only
    have yes : (Operation.truncate.result x.val).ok := status x
    rw [if_pos yes]; rfl
  · rfl
  · unfold Operation.spec; dsimp only
    have eq : (Operation.resize.result x.val).ok = b := x.property
    rw [eq,←seed_value x]; cases b <;> rfl

private def summary (q : Operation) (b : Bool) (c : Worker p proc q.kind α) :
    Summary (env (α:=α) q b) p (entry (env q b) proc (raw α q .original)) 0 :=
  ⟨flag q b,raw α q .next,1,c.cost,false,fun x => by
    let r := x.val
    let i := q.input r
    let o := q.after r
    have run := c.executes i
    change Returns p i.policy (c.cost.bound (q.work r)) (Machine.frame proc (q.kind.args i i.deq)) i.mem
      o.ok (q.kind.args i o.deq) o.mem at run
    have item : (env q b x).value (seed α) = some (Resident.value i.item) := by
      rw [seed_value]; cases q <;> rfl
    have input : (env q b x).slots (raw α q .original) = q.kind.args i i.deq := by
      cases q <;> simp only [Operation.kind,Kind.args,←item] <;> rfl
    have output : (env q b x).slots (raw α q .next) = q.kind.args i o.deq := by
      cases q <;> simp only [Operation.kind,Kind.args,←item] <;> rfl
    rw [show o.ok = flag q b from status x,←input,←output] at run
    cases q <;> exact run,by intro h; contradiction⟩

def paths [DecidableEq Instr] (p : Checked) (q : Operation) : Cases (q.spec (α:=α)) Bool Mark (Payload Mark State) p where
  all := [false,true]
  covers := by intro b; cases b <;> decide
  classify := accepted q
  world := env q
  pattern := pattern α q
  meaning := meaning q
  reader b := {
    primitive := structured? values
    worker := fun proc f m => do
      if h : m = 0 ∧ f = raw α q .original then
        let c ← raw? p proc q.kind α
        return h.1 ▸ h.2 ▸ summary q b c
      none}
end Public

def certify? [DecidableEq Instr] (p : Checked) (proc : CheckedProc) (q : Operation) : Option (Certificate p proc q) :=
  ScalarCall.certify? (Public.paths p q) proc false q.arity

end Resize

end Vive.Core.Reference.Library.WordDeque
