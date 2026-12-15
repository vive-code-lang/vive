-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Frame
import Vive.Core.Reference.FrameOccupancy.Arena.Inventory
import Vive.Core.Reference.ElementLoan

namespace Vive.Core.Reference.Ownership
open Destruction

/-- A past disposal remains an observable disposal in both streams. -/
def Appends (m n : Memory) :=
  m.released.toList <+: n.released.toList ∧ m.hostReleased.toList <+: n.hostReleased.toList

theorem Appends.same (ids : m.released = n.released) (tokens : m.hostReleased = n.hostReleased) :
    Appends m n := by simp [Appends,ids,tokens]

theorem Appends.dispose (inv : Inventory) (m : Memory) : Appends m (inv.apply m) :=
  ⟨⟨inv.owners,by simp [Inventory.apply]⟩,⟨inv.handles,by simp [Inventory.apply]⟩⟩

theorem Appends.trans (a : Appends m n) (b : Appends n r) : Appends m r :=
  ⟨a.1.trans b.1,a.2.trans b.2⟩

/-- Only writes and loans can affect the bytes or the occupancy of a region. -/
def keepsRegions : Op → Bool
  | .object (.write ..) | .byteStore .. | .restore .. | .lend .. => false
  | _ => true

/-- A primitive keeps all past receipts. The instruction determines
    which parts of memory it can edit. -/
structure MemoryFrame (op : Op) (m n : Memory) : Prop where
  receipts : Appends m n
  regions : keepsRegions op → n.regions = m.regions ∧ n.vacantRegions = m.vacantRegions
  arenas : (∀ t, op ≠ .destination t) → Arena.Unchanged m n

private theorem established (raw : runOp policy s m op = .ok out)
    (h : Result.Ensures (fun r => MemoryFrame op m r.mem) (runOp policy s m op)) : MemoryFrame op m out.mem := by
  unfold Result.Ensures at h
  exact h _ raw

theorem memory_frame (raw : runOp policy s m op = .ok out) : MemoryFrame op m out.mem := by
  cases op <;> try contradiction
  case drop =>
    obtain ⟨v,_,done⟩ := Result.bind_ok raw
    cases done
    obtain ⟨_,checked⟩ := inventory_exists v
    rw [release_inventory checked]
    exact ⟨.dispose _ _,fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩
  case host =>
    rw [(host_frame raw).1]
    exact ⟨.same rfl rfl,fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩
  case lend =>
    obtain ⟨_,_,_,_,_,rfl⟩ := ElementLoan.lent raw
    exact ⟨.same rfl rfl,fun h => (Bool.false_ne_true h).elim,fun _ => ⟨rfl,rfl⟩⟩
  case restore =>
    obtain ⟨_,closed,_⟩ := ElementLoan.restored raw
    rw [closed.frame]
    exact ⟨.same rfl rfl,fun h => (Bool.false_ne_true h).elim,fun _ => ⟨rfl,rfl⟩⟩
  case' destination x => cases x
  case' object x => cases x
  all_goals
    apply established raw
    simp only [runOp,projectWindow,objectOp,destinationOp,newOwner]
    repeat' first
      | intro _
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | exact ⟨.same rfl rfl,fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩
      | exact ⟨.same rfl rfl,fun _ => ⟨rfl,rfl⟩,fun h => (h _ rfl).elim⟩
      | exact ⟨.same rfl rfl,fun h => (Bool.false_ne_true h).elim,fun _ => ⟨rfl,rfl⟩⟩
      | split
      | unfold Reference.request; split

theorem Arena.ordinary (other : ∀ t, op ≠ .destination t)
    (raw : runOp policy s m op = .ok out) : Arena.Unchanged m out.mem := (memory_frame raw).arenas other

end Vive.Core.Reference.Ownership
