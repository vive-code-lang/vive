-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Objects.Memory

/-!
# Reads from an unchanged physical object

A typed location determines an allocation independently of its byte
offset. Equality of that allocation, including any automatic lifetime,
suffices for the same byte projection and decoded value.
-/
namespace Vive.C.Service.Body.Objects

open C.Storage (Base Types Address Location)

def SameAt (w z : World) : Base → Prop
  | .automatic slot .. => w.life[slot]? = z.life[slot]? ∧ w.cells[slot]? = z.cells[slot]?
  | .owned i => w.heap[i]? = z.heap[i]?
  | .elements i => w.regions[i]? = z.regions[i]?
  | .literal _ | .table .. | .null => True

theorem SameAt.element {addr : Address} (h : SameAt w z addr.base) (ts : Types) :
    element w ts addr = element z ts addr := by
  rcases addr with ⟨base,off,len,pos⟩
  cases base <;> simp_all [SameAt,Objects.element,object]

theorem SameAt.bytes {l : Location} (h : SameAt w z l.addr.base) (ts : Types) :
    bytes ts w l = bytes ts z l := by simp only [Objects.bytes,locate,h.element]

theorem SameAt.load {l : Location} (h : SameAt w z l.addr.base) (ts : Types) :
    load ts w l = load ts z l := by simp only [Objects.load,h.bytes]

end Vive.C.Service.Body.Objects
