-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Inventory
import Vive.C.Sync.Carried.Publication

/-! A public method invocation contains its caller-supplied operands. Lock and close receive only a handle, so the pointer and element are recovered from the current cell inventory. The raw operation must be enabled at its reached provider call. A blocking acquire requires a final available lock after the prescribed earlier errors. An unlock carries the original guard pointer and the current replacement value. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}
open Lock (IssuedAt Served)
variable {p : Program} {ty : TypeInfo} {r : Role} {d : Decision} {x : Input α} {h last : Heap α}
variable {e : Choices} {s : Scenario} {old : Buf} {bytes : UInt64}
open Core.Reference (Value Memory)
open Core.Reference.Library.SharedCell (full handle guardValue)
variable {view : α → Value}
open Typed (Host Options Permit)
open Core.Reference.Scheduler (World)
open Core.Reference.Interleaving.Segments (Clock)
variable {q : Core.CheckedProc} {src : Core.Checked} {state : Host} {w : World}

inductive Invocation (α : Type)
  | create (value : α)
  | clone (key : UInt64)
  | release (key : UInt64)
  | lock (key : UInt64) (wait : Bool)
  | unlock (key ptr : UInt64) (value : α)
  | close (key : UInt64)
  deriving DecidableEq,Repr

def Invocation.role : Invocation α → Role
  | .create .. => .create
  | .clone _ => .call .retain
  | .release _ => .call .release
  | .lock _ w => .call (.lock w)
  | .unlock .. => .call .unlock
  | .close _ => .call .close

def capture (x : Input α) : Role → Invocation α
  | .create => .create x.item
  | .call .retain => .clone x.handle
  | .call .release => .release x.handle
  | .call (.lock w) => .lock x.handle w
  | .call .unlock => .unlock x.handle x.data x.item
  | .call .close => .close x.handle

@[simp] theorem role_capture : (capture x r).role = r := by cases r <;> first | rfl | (rename_i o; cases o <;> rfl)

def Invocation.inputs : Invocation α → Frame UInt64 α
  | .create v => [item v,.vacant,.vacant]
  | .clone k | .close k => [num k,.vacant]
  | .release k => [num k]
  | .lock k _ => [num k,.vacant,.vacant,.vacant]
  | .unlock k ptr v => [num k,buf (Lock.empty ptr),item v,.vacant]

def Invocation.args (f : α → Value) : Invocation α → Core.Reference.Slots
  | .create v => #[some (f v),none,none]
  | .clone k | .close k => #[some (handle k),none]
  | .release k => #[some (handle k)]
  | .lock k _ => #[some (handle k),none,none]
  | .unlock k _ v => #[some (guardValue k),some (f v),none]

theorem inputs_capture (x : Input α) (r : Role) : (capture x r).inputs = x.values.inputs r := by
  cases r <;> first | rfl | (rename_i o; cases o <;> rfl)

theorem args_capture (x : Input α) (r : Role) : (capture x r).args view = Typed.args (sample view x policy mem) r := by
  cases r <;> first | rfl | (rename_i o; cases o <;> rfl)

def admissible (h : Heap α) (e : Choices) : Invocation α → Prop
  | .create _ => ∀ d, e.data = some d → d ≠ 0 ∧ h.cells d = none ∧
      Shared.Ready h.shared (.create (Lock.full d) e.source.key e.source.initialized)
  | .clone k => Shared.Ready h.shared (.retain k)
  | .release k => Shared.Ready h.shared (.release k)
  | .lock k w => Shared.Ready h.shared (.lock k e.source.actor (if w then 1 else 0) e.source.denied) ∧
      (w → e.source.denied = false ∧ ∀ c, h.shared k = some c → c.owner = none)
  | .unlock k ptr _ => Shared.Ready h.shared (.unlock k e.source.actor (Lock.full ptr)) ∧ backing h k = some (Lock.full ptr)
  | .close k => Shared.Ready h.shared (.close k e.source.observed)

def describes (h : Heap α) (e : Choices) (i : Invocation α) (s : Scenario) (x : Input α) (old : Buf) :=
  capture x s.role = i ∧ s.ready e x h old ∧ attached s x old

abbrev Classified (h : Heap α) (e : Choices) (i : Invocation α) := ∃ s x old, describes h e i s x old

theorem live_heap (same : state.heap = project view h) : Shared.Live h.shared := by
  have live := state.valid
  rw [same] at live
  constructor
  · have empty := live.nil
    unfold project at empty
    cases hit : h.shared 0 <;> first | rfl | (rw [hit] at empty; cases empty)
  · intro k c got
    have eq : project view h k = some (projectCell view h c) := by simp [project,got]
    exact live.safe _ _ eq

theorem Packed.loaded (p : Packed h) (found : h.shared k = some cell) :
    ∃ (x : Input α), x.handle = k ∧ cell.payload = x.values.full ∧ readable x h := by
  obtain ⟨full_,pos,v,slot⟩ := p.live k cell.payload (by simp [backing,found])
  exact ⟨⟨cell.payload.data,k,v⟩,rfl,full_,pos,slot⟩

end Vive.C.Sync.Carried
