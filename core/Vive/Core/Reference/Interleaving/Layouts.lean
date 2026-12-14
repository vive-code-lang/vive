-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotNames
import Vive.Core.Reference.FrameOccupancy.Layout
import Vive.Core.ReferenceFacts

/-! Layout checks and element strides shared by byte-origin and scheduler readers. -/
namespace Vive.Core.Reference.Interleaving

def objectWidth (rs : List Record) (t : Ty) :=
  ((ObjectShape.ofType rs t).toOption.map (·.layout.size)).getD 0

def Hosted.editable (d : Proc) (i : Nat) := (Check.slotAt d i).ty.isExclusiveView

theorem Hosted.editable_eq (d : Proc) (i : Nat) : editable d i = d.slots[i]?.any (·.ty.isExclusiveView) := by
  rw [editable,Check.slotAt_eq,getElem!_def]
  cases d.slots[i]? <;> rfl

/-- A typed view counts objects. All other descriptors count bytes. -/
def Hosted.width (rs : List Record) (d : Proc) (i : Nat) : Nat :=
  match (Check.slotAt d i).ty with
  | .view _ t => objectWidth rs t
  | _ => 1

namespace Objects
open FrameOccupancy.Composition

/-- Check the layout actually stored in the instruction, including the
    extent of each product member and the arity of nested arrays. -/
def fits (rs : List Record) (shape : ObjectShape) (ty : Layout) : Bool :=
  match shape, ty with
  | .scalar t,k => layout rs t == k
  | .array _ elem,.product ts =>
    ts.length * elem.layout.size ≤ shape.layout.size && ts.all (fun t => fits rs elem (layout rs t))
  | .product _ fields,.product ts =>
    ((fields.attach.zip shape.layout.offsets).zip ts).all fun ((field,off),t) =>
      off + field.val.layout.size ≤ shape.layout.size && fits rs field.val (layout rs t)
  | _,_ => false
termination_by sizeOf shape
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem field.property
    simp; omega

end Objects
end Vive.Core.Reference.Interleaving
