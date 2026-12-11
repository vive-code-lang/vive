-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Retention
import Vive.C.Service.Body.Scheduling.Peers
import Vive.C.Service.Body.Scheduling.Separation
import Vive.C.Service.Body.Scheduling.Frontier

/-!
# Stability of a parked subtree

Keep the captured child arguments and all transitively reachable
storage. A read at any reference in any parked invocation therefore
sees the same object bytes. This includes the indirect caller locations
of a child that has already activated.
-/
namespace Vive.C.Service.Body.Scheduling

namespace Peer

def inputs (p : Peer) (w : World) : Option Captured :=
  match p.task with
  | .queued => if p.right then p.scope.right else capture (p.scope.parent.activate w) p.scope.site.left.call
  | _ => none

def roots (p : Peer) (w : World) := Inventory.side w p.scope p.right p.task

def Frozen (p : Peer) (w z : World) :=
  p.inputs w = p.inputs z ∧ ∃ xs, p.roots w = some xs ∧ p.roots z = some xs ∧ Inventory.Retained w z xs

/-- A running or returned worker carries its own roots. A queued
    child does too once the parent has captured its arguments. -/
private def recorded (p : Peer) : Bool :=
  match p.task with
  | .queued => p.right && p.scope.right.isSome
  | _ => true

private theorem stored (p : Peer) (h : p.recorded) (w z : World) :
    p.inputs w = p.inputs z ∧ ∃ xs, p.roots w = some xs ∧ p.roots z = some xs := by
  obtain ⟨scope,right,task⟩ := p
  cases task <;> try exact ⟨rfl,_,rfl,rfl⟩
  obtain ⟨rfl,ready⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨args,captured⟩ := Option.isSome_iff_exists.mp ready
  change scope.right = some args at captured
  refine ⟨rfl,Inventory.held args,?_,?_⟩ <;> simp [roots,Inventory.side,captured]

local instance [DecidableEq α] : DecidableEq (Array α) := sharedEq

/-- Scheduler and protocol state can change without touching the
    storage reachable from a parked worker's arguments. -/
private def sameStorage (w z : World) := withPtrEq w z (fun _ =>
  decide (w.cells = z.cells ∧ w.life = z.life ∧ w.rows = z.rows ∧
    w.regions = z.regions ∧ w.heap = z.heap)) (by rintro rfl; simp)

private theorem keeps (eq : sameStorage w z) : Inventory.Retained w z xs := by
  simp only [sameStorage,withPtrEq,decide_eq_true_eq] at eq
  obtain ⟨cells,life,rows,regions,heap⟩ := eq
  intro place _
  cases place <;> simp [Inventory.Same,cells,life,rows,regions,heap]

def intact (p : Peer) (w z : World) : Bool :=
  if p.recorded then
    sameStorage w z || (p.roots w).any (Inventory.intact w z)
  else match p.roots w with
    | none => false
    | some xs => decide (p.inputs w = p.inputs z) && decide (p.roots z = some xs) && Inventory.intact w z xs

theorem sound {p : Peer} (ok : p.intact w z) : p.Frozen w z := by
  unfold intact at ok
  split at ok
  · rename_i known
    obtain ⟨input,xs,left,right⟩ := p.stored known w z
    refine ⟨input,xs,left,right,?_⟩
    simp only [left,Option.any,Bool.or_eq_true] at ok
    rcases ok with eq | checked
    · exact keeps eq
    · exact Inventory.preserved checked
  split at ok <;> try contradiction
  rename_i xs seen
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,xs,seen,ok.1.2,Inventory.preserved ok.2⟩

namespace Frozen
variable {p : Peer}

theorem held (h : p.Frozen w z) (a : p.roots w = some xs) : Inventory.Retained w z xs := by
  obtain ⟨_,ys,e,_,same⟩ := h
  cases Option.some.inj (e.symm.trans a)
  exact same

theorem frame (h : p.Frozen w z) (active : f ∈ Inventory.live p.task) : Inventory.Retained w z (Inventory.frame f) := by
  obtain ⟨_,xs,start,_,retained⟩ := h
  intro place from_
  exact retained place ((from_.widen (Inventory.in_task active)).widen (Inventory.subset start))

theorem bank (h : p.Frozen w z) (active : f ∈ Inventory.live p.task) (held : i ∈ f.banks) :
    w.rows[i]? = z.rows[i]? :=
  (h.frame active).bank (.root (Inventory.bank held))

theorem location (h : p.Frozen w z) (active : f ∈ Inventory.live p.task) (held : f.at? i = some l) :
    Objects.SameAt w z l.addr.base :=
  (h.frame active).location fun _ key => .root (Inventory.indirect held key)

/-- Storage reads in the parked thread before and after the selected
    thread updates the shared world. -/
theorem read (h : p.Frozen w z) (active : f ∈ Inventory.live p.task) (held : f.at? i = some l) :
    Objects.bytes ts w l = Objects.bytes ts z l ∧ Objects.load ts w l = Objects.load ts z l :=
  ⟨(h.location active held).bytes ts,(h.location active held).load ts⟩

end Frozen
end Peer

end Vive.C.Service.Body.Scheduling
