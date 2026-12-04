-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Method
import Vive.C.Sync.Shared.Transition

/-! Enumerate completed operations of the shared-cell runtime. The current count and optional lock owner are the only metadata a method observes. A source payload and a C descriptor can therefore instantiate the same scenario, while already-held guards may supply an edited payload on unlock. The conditions follow the actual allocator, count load and mutex outcomes. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}
open Shared (External Thread)

inductive Scenario
  | noBuffer | noCell | uninitialized | created
  | cloned (count : UInt64) (owner : Option Thread)
  | released (count : UInt64) (owner : Option Thread)
  | declined (count : UInt64) (owner : Option Thread)
  | locked (wait : Bool) (count : UInt64)
  | unlocked (count : UInt64)
  | busy (count : UInt64) (owner : Option Thread)
  | closed
  deriving DecidableEq, Repr

def Role.request (e : External) (id : UInt64) (v : α) : Role → Shared.Request α
  | .create => .create v e.key e.initialized
  | .call .retain => .retain id
  | .call .release => .release id
  | .call (.lock w) => .lock id e.actor (if w then 1 else 0) e.denied
  | .call .unlock => .unlock id e.actor v
  | .call .close => .close id e.observed

def Role.answer (id : UInt64) (v : α) (accepted : Bool) (r : Role) : Shared.Reply α :=
  if !accepted then .refused else match r with
  | .create => .id id
  | .call (.lock _) | .call .close => .value v
  | _ => .ack

namespace Scenario

def role : Scenario → Role
  | .cloned .. => .call .retain
  | .released .. => .call .release
  | .declined .. => .call (.lock false)
  | .locked w _ => .call (.lock w)
  | .unlocked .. => .call .unlock
  | .busy .. | .closed => .call .close
  | _ => .create

def decision : Scenario → Decision
  | .noBuffer => .exhausted
  | .noCell | .uninitialized | .declined .. | .busy .. => .denied
  | _ => .accepted

def retry : Scenario → Bool | .locked true _ => true | _ => false

def count (s : Scenario) (n : Nat) := if s.retry then n else 0

theorem allowed (s : Scenario) (n : Nat) : Allowed s.role s.decision (s.count n) := by
  cases s <;> first | exact ⟨rfl,.inl rfl⟩ | (rename_i w _; cases w <;> first | exact ⟨rfl,.inl rfl⟩ | exact ⟨rfl,.inr rfl⟩)

def valid (e : External) (id : UInt64) : Scenario → Prop
  | .noBuffer => True
  | .noCell => e.key = none
  | .uninitialized => e.key = some id ∧ id ≠ 0 ∧ e.initialized = false
  | .created => e.key = some id ∧ id ≠ 0 ∧ e.initialized = true
  | .cloned n _ => n.toNat+1 < 2^64
  | .released n o => n ≠ 0 ∧ (n = 1 → o = none)
  | .declined n o => n ≠ 0 ∧ (e.denied ∨ o ≠ none)
  | .locked _ n => n ≠ 0 ∧ e.denied = false
  | .unlocked _ => True
  | .busy n _ => e.observed.getD n ≠ 0
  | .closed => e.observed.getD 0 = 0

def has (e : External) (h : Shared.Heap α) (id : UInt64) (v old : α) : Scenario → Prop
  | .noBuffer | .noCell => True
  | .uninitialized | .created => h id = none
  | .cloned n o | .released n o | .declined n o | .busy n o => h id = some ⟨n,o,old⟩
  | .locked _ n => h id = some ⟨n,none,v⟩
  | .unlocked n => h id = some ⟨n,some e.actor,old⟩
  | .closed => h id = some ⟨0,none,v⟩

def table (e : External) (h : Shared.Heap α) (id : UInt64) (v old : α) : Scenario → Shared.Heap α
  | .created => Shared.put h id (some ⟨1,none,v⟩)
  | .cloned n o => Shared.put h id (some ⟨n+1,o,old⟩)
  | .released n o => Shared.put h id (some ⟨n-1,o,old⟩)
  | .locked _ n => Shared.put h id (some ⟨n,some e.actor,v⟩)
  | .unlocked n => Shared.put h id (some ⟨n,none,v⟩)
  | .closed => Shared.put h id none
  | _ => h

theorem transition {id : UInt64} {s : Scenario} (active : s ≠ .noBuffer) (ok : s.valid e id) (slot : s.has e h id v old) :
    ∃ es, Shared.Transition h (s.role.request e id v) ⟨s.table e h id v old,s.role.answer id v s.decision.ok,es⟩ := by
  cases s <;> simp only [valid,has] at ok slot
  case noBuffer => contradiction
  case noCell => simp only [role,Role.request,ok]; exact ⟨_,.nomem⟩
  case uninitialized => simp only [role,Role.request,ok.1,ok.2.2]; exact ⟨_,.failed slot ok.2.1⟩
  case created => simp only [role,Role.request,ok.1,ok.2.2]; exact ⟨_,.create slot ok.2.1⟩
  case cloned => exact ⟨_,.retain slot ok⟩
  case released => exact ⟨_,.release slot ok.1 ok.2⟩
  case declined =>
    simp only [role,Role.request]
    cases choice : e.denied
    · exact ⟨_,.trylock slot ok.1 (ok.2.resolve_left (by simp [choice]))⟩
    · exact ⟨_,.error slot ok.1⟩
  case locked => simp only [role,Role.request,ok.2]; exact ⟨_,.took slot ok.1 rfl⟩
  case unlocked => exact ⟨_,.unlocked slot rfl⟩
  case busy => exact ⟨_,.busy slot ok⟩
  case closed => exact ⟨_,.close slot ok rfl rfl⟩

end Scenario

end Vive.C.Sync.Carried
