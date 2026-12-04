-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Registers

/-! Describe each public method by its live operands and ownership transfers. The C caller may retain stale bits in moved slots, so this description includes its complete private parameter frame as well as the logical operations. Every transfer uses the same one-element backing allocation and its current payload. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}
open Core.Reference.Library.SharedCell (flag)

structure Values (W α : Type) where
  zero : W
  one : W
  ptr : W
  key : W
  value : α

def template : Values Name Unit := ⟨.num 0,.num 1,.ptr,.key,()⟩
def Input.values (x : Input α) : Values UInt64 α := ⟨0,1,x.data,x.handle,x.item⟩

inductive Decision
  | exhausted | denied | accepted
  deriving DecidableEq, Repr

def Decision.ok : Decision → Bool | .accepted => true | _ => false

def Role.may (r : Role) : Decision → Bool
  | .accepted => true
  | .exhausted => r == .create
  | .denied => (r matches .create | .call (.lock false) | .call .close)

def Role.retry : Role → Bool
  | .call op => op.retry
  | _ => false

def Allowed (r : Role) (d : Decision) (n : Nat) := r.may d ∧ (n = 0 ∨ r.retry)

namespace Values
variable (x : Values W α)

def empty := Buffer.mk x.ptr x.zero x.one
def full := Buffer.mk x.ptr x.one x.one
def clear := Buffer.mk x.zero x.zero x.zero
def wait_ (w : Bool) := if w then x.one else x.zero
def inputs : Role → Frame W α
  | .create => [item x.value,.vacant,.vacant]
  | .call .retain | .call .close => [num x.key,.vacant]
  | .call .release => [num x.key]
  | .call (.lock _) => [num x.key,.vacant,.vacant,.vacant]
  | .call .unlock => [num x.key,buf x.empty,item x.value,.vacant]

def success : Role → Frame W α
  | .create => [item x.value,num x.key,num x.key]
  | .call .retain => [num x.key,num x.key]
  | .call .close => [num x.key,item x.value]
  | .call .release => [num x.key]
  | .call (.lock _) => [num x.key,num x.key,buf x.empty,item x.value]
  | .call .unlock => [num x.key,buf x.empty,item x.value,num x.key]

def out (r : Role) (d : Decision) : Exit W α :=
  if d.ok then ⟨.success,x.success r⟩ else ⟨.failure,x.inputs r⟩

def allocate (ok : Bool) : Event W α := ⟨.init,if ok then .buffer x.empty else .refused⟩
def put : Event W α := ⟨.put x.empty x.value,.buffer x.full⟩
def take : Event W α := ⟨.take x.full,.item x.empty x.value⟩
def release : Event W α := ⟨.free x.empty,.buffer x.clear⟩

def opening : Role → List (Event W α)
  | .create => [x.allocate true,x.put]
  | .call .unlock => [x.put]
  | _ => []

def ask : Role → Request W α
  | .create => .create x.full
  | .call .retain => .retain x.key
  | .call .release => .release x.key
  | .call (.lock w) => .lock x.key (x.wait_ w)
  | .call .unlock => .unlock x.key x.full
  | .call .close => .close x.key

def receipt : Role → Reply W α
  | .create => .id x.key
  | .call (.lock _) | .call .close => .buffer x.full
  | _ => .ack

def raw (r : Role) (ok : Bool) : Event W α := ⟨x.ask r,if ok then x.receipt r else .refused⟩

def suffix : Role → Bool → List (Event W α)
  | .create,false | .call .close,true => [x.take,x.release]
  | .call (.lock _),true => [x.take]
  | _,_ => []

def ops (r : Role) (d : Decision) (n : Nat) :=
  if d = .exhausted then [x.allocate false]
  else x.opening r ++ List.replicate n (x.raw r false) ++ x.raw r d.ok :: x.suffix r d.ok

end Values

variable {x : Input α}

theorem inputs_eq (r : Role) : x.bind.slots (template.inputs r) = x.values.inputs r := by
  cases r <;> first | rfl | (rename_i o; cases o <;> rfl)

private theorem success_eq (r : Role) : x.bind.slots (template.success r) = x.values.success r := by
  cases r <;> first | rfl | (rename_i o; cases o <;> rfl)

theorem out_eq (r : Role) (d : Decision) : x.bind.result (template.out r d) = x.values.out r d := by
  unfold Values.out
  split <;> simp [Map.result,inputs_eq,success_eq]

private theorem before (r : Role) : (template.opening r).map x.event = x.values.opening r := by
  cases r <;> first | rfl | (rename_i o; cases o <;> rfl)

private theorem raw_eq (r : Role) (b : Bool) : x.event (template.raw r b) = x.values.raw r b := by
  cases b <;> cases r <;> try rfl
  all_goals rename_i op; cases op <;> try rfl
  all_goals rename_i w; cases w <;> rfl

private theorem after_ (r : Role) (b : Bool) : (template.suffix r b).map x.event = x.values.suffix r b := by
  cases b <;> cases r <;> first | rfl | (rename_i o; cases o <;> rfl)

theorem ops_eq (r : Role) (d : Decision) (n : Nat) : (template.ops r d n).map x.event = x.values.ops r d n := by
  unfold Values.ops
  split
  · rfl
  · simp [before,after_,raw_eq]

end Vive.C.Sync.Carried
