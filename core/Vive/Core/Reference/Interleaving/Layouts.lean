-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Core.Reference.FrameOccupancy.Layout
import Vive.Core.ReferenceFacts

/-! Layout checks and element strides shared by byte-origin and scheduler readers. -/
namespace Vive.Core.Reference.Interleaving

def objectWidth (rs : List Record) (t : Ty) :=
  ((ObjectShape.ofType rs t).toOption.map (·.layout.size)).getD 0

/-- A typed view counts objects. All other descriptors count bytes. -/
def Hosted.width (rs : List Record) (d : Proc) (i : Nat) : Nat :=
  match d.slots[i]!.ty with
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

def scale (v : ByteView) (width : Nat) := {v with length := v.length * width}

@[simp] theorem bytes (v : ByteView) : scale v 1 = v := by simp [scale]

theorem scaled (h : ByteOrigin.Within v w) (a b : Nat) (pos : 0 < a) (bound : b ≤ a) :
    ByteOrigin.Within (scale v a) (scale w b) := by
  refine ⟨h.region, h.lower, ?_⟩
  have lower := h.lower
  have upper := h.upper
  change w.start + w.length * b ≤ v.start + v.length * a
  have limit := Nat.mul_le_mul_left w.length bound
  cases a with
  | zero => contradiction
  | succ n =>
    have scaled := Nat.mul_le_mul_right n (show w.length ≤ v.length by omega)
    simp only [Nat.mul_succ] at limit ⊢
    omega

end Objects
end Vive.Core.Reference.Interleaving

namespace Vive.Core.Reference.ByteOrigin

theorem extent_scale (v : ByteView) (w : Nat) : extent v w = Interleaving.Objects.scale v w := by
  simp only [extent,Interleaving.Objects.scale]; split <;> simp_all

end Vive.Core.Reference.ByteOrigin
