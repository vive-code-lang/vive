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

def intact (p : Peer) (w z : World) : Bool :=
  match p.roots w with
  | none => false
  | some xs => decide (p.inputs w = p.inputs z) && decide (p.roots z = some xs) && Inventory.intact w z xs

theorem sound {p : Peer} (ok : p.intact w z) : p.Frozen w z := by
  unfold intact at ok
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
