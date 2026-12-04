-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Execution
import Vive.C.Sync.Carried.Typed.Supply

/-! Project a physical shared table into the typed provider by reading the allocated element of each shared descriptor. Counts and current owners are preserved. A relation on the one consumed or returned object specifies its typed value. Only modifications of backing storage need disjointness from other shared keys. -/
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

def sample (view : α → Value) (x : Input α) (policy : Core.RunPolicy) (m : Memory) : Typed.Sample :=
  {key := x.handle,item := view x.item,policy,mem := m}

def payloadAt (view : α → Value) (h : Heap α) (b : Buf) :=
  (h.cells b.data).join.elim (Core.Reference.Library.SharedCell.empty) (full ∘ view)

def projectCell (view : α → Value) (h : Heap α) (cell : Shared.Cell Buf) :=
  Shared.Cell.mk cell.count cell.owner (payloadAt view h cell.payload)

def project (view : α → Value) (h : Heap α) : Shared.Heap Value := fun k => (h.shared k).map (projectCell view h)

theorem has (hold : h.cells x.data = some (some x.item)) : payloadAt view h x.values.full = full (view x.item) := by
  unfold payloadAt
  change (h.cells x.data).join.elim _ _ = _
  rw [hold]; rfl

theorem applies {start : Typed.Host} (same : start.heap = project view h) (ok : s.ready e x h old) :
    Typed.Ready s e.source (sample view x policy mem) start (payloadAt view h old) := by
  refine ⟨ok.1,?_⟩
  rw [same]
  have slot := ok.2.1
  have backed := ok.2.2
  cases s <;> simp only [Scenario.has] at slot ⊢ <;> try trivial
  all_goals simp only [sample,project,slot,Option.map,projectCell]
  all_goals first | rfl | rw [has (x := x) backed.2]

def Private (h : Heap α) (id ptr : UInt64) := ∀ k c, k ≠ id → h.shared k = some c → c.payload.data ≠ ptr

def Scenario.writes : Scenario → Bool | .created | .unlocked _ | .closed => true | _ => false

def Exclusive (h : Heap α) (x : Input α) (s : Scenario) := s.writes → Private h x.handle x.data

private theorem project_other {k id ptr : UInt64} (ne : k ≠ id) (free : Private h id ptr) :
    project view ((h.exchange id cell).write ptr v) k = project view h k := by
  simp only [project,Lock.Heap.mutex,Lock.Heap.exchange,Shared.put,ne,↓reduceIte]
  cases eq : h.shared k
  · rfl
  · have diff := (free k _ ne eq).symm
    simp [projectCell,payloadAt,Lock.Heap.write,diff]

theorem exchange {id : UInt64} : project view (h.exchange id v) = Shared.put (project view h) id (v.map (projectCell view h)) := by
  funext k
  by_cases eq : k = id <;> simp [project,Lock.Heap.exchange,Shared.put,eq] <;> rfl

private theorem updated (private_ : Private h x.handle x.data) :
    project view (stored (h.exchange x.handle (some ⟨count,owner,x.values.full⟩)) x) =
      Shared.put (project view h) x.handle (some ⟨count,owner,full (view x.item)⟩) := by
  funext k
  by_cases eq : k = x.handle
  · subst k
    simp [project,stored,Shared.put,projectCell,payloadAt,Values.full,Input.values,Lock.Heap.written]
  · rw [Shared.put,if_neg eq]
    exact project_other eq private_

private theorem removed (private_ : Private h x.handle x.data) :
    project view ((h.exchange x.handle none).write x.data none) = Shared.put (project view h) x.handle none := by
  funext k
  by_cases eq : k = x.handle
  · subst k; simp [project,Shared.put]
  · rw [Shared.put,if_neg eq]; exact project_other eq private_

theorem corresponds (ok : s.ready e x h old) (private_ : Exclusive h x s) :
    project view (s.final_ e x h old) =
      s.table e.source (project view h) x.handle (full (view x.item)) (payloadAt view h old) := by
  cases s <;> try rfl
  case created => exact updated (private_ rfl)
  case cloned => exact exchange
  case released => exact exchange
  case unlocked => exact updated (private_ rfl)
  case closed => exact removed (private_ rfl)
  case locked w n =>
    change project view (h.exchange _ _) = _
    rw [exchange]
    simp only [Option.map,projectCell,has (x := x) ok.2.2.2,Scenario.table]

end Vive.C.Sync.Carried
