-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Group.Fuel

namespace ViveProofs.Renderer.Objects.Group
open Vive Core Reference Native ObjectC.Group
open C.Objects.Machine (Bases)
open ObjectC.Machine (InitialCells Cells)
open FrameOccupancy.Composition (Inputs)
variable {p : Checked}

def Entry (im : Image p root sym u) (base : Bases) (m : Memory) (s : Slots) (c : Cells) :=
  Inputs p.records im.proc.decl s ∧ InitialCells im.worker.worker.params.length im.scope base m s c ∧
    ObjectC.Locals.Frozen (provided im.top.anchors []) (needs im.top.anchors 0) im.scope c [] (guards im.top.anchors 0)

abbrev first (im : Image p root sym u) (s : Slots) (m : Memory) := Machine.Next.next (Machine.frame im.proc s) [] m

theorem state (im : Image p root sym u) (typed : Core.Typing.WellTyped p root notes) (input : Entry im base m args c)
    (fuel : Nat) :
    ∃ t, Snapshot im notes policy base (first im args m) fuel t (C.Objects.Group.state u sym base fuel c m.regions) := by
  rw [C.Objects.Group.state_eq]
  apply trace typed
  simp only [C.Objects.Group.start,C.Objects.Group.begin_,id_eq,im.parsed,C.Objects.Machine.initial,Image.worker,im.top.layout.1]
  have cur : Current im notes policy base m im.top (entrySlots im.proc args) 0 (entrySlots im.proc args)
      (c ++ Array.replicate im.worker.worker.locals.length none) [] :=
    ⟨im.first,.enter typed (.enter im.named) input.1,.entry,frame im.top input.2.1,⟨input.2.2.bind,Known.entry⟩,freshFields im.top input.2.1⟩
  exact .active cur .root

/-- The complete group runs from the supplied arguments, including
    distinct nested invocations of the same compiled worker. -/
theorem worker (im : Image p root sym u) (typed : Core.Typing.WellTyped p root notes) (input : Entry im base m args c)
    (fuel : Nat) : Agreement im notes policy base (first im args m) fuel (C.Objects.Group.run u sym base fuel c m.regions) := by
  obtain ⟨_,step⟩ := state (policy := policy) im typed input fuel
  exact ⟨_,_,step,rfl⟩

end ViveProofs.Renderer.Objects.Group
