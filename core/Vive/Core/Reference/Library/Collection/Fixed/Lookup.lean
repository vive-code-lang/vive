-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Fixed.Access

/-! An admitted row index identifies exactly one row-width part
    of the backing vector. The product is representable before
    the wrapping offset calculation is used. -/
namespace Vive.Core.Reference.Library.Collection

namespace Fixed

namespace Reader
def offset : Scalar := .bin .mul idx width
def allowed := Question.cmp .lt idx rows
def inside := Question.range cells offset width
def segment := Collection.part cells offset width
def before_ := [some table.ref,some (bits idx),none]
def after_ := fill [table.ref,bits idx,segment]
def get : Contract :=
  let failure := refuse before_
  ⟨before_,.branch allowed (.branch inside (success after_) failure) failure⟩
variable (r : Fixed.Input (Fixed.Source × UInt64))
private abbrev t := r.data.1.val
private abbrev k := r.data.2.toNat
private abbrev valid := k r < (t r).count.toNat
private theorem ok : allowed.test (item r)=decide (valid r) := rfl
private theorem pos (h : valid r) : index (item r) offset = (t r).first (k r) := by
  have bound := Table.Valid.bound r.data.1.property h
  have size := Dense.sized r.data.1.property.allocation
  have within : (t r).first (k r) < 2^64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right ..) bound) size
  change (r.data.2*(t r).width).toNat=_
  exact (UInt64.toNat_mul ..).trans (Nat.mod_eq_of_lt within)
private theorem part_ (yes : valid r) : inside.test (item r)=true := by
  have bound := Table.Valid.bound r.data.1.property yes
  change decide (index (item r) offset+(t r).width.toNat≤((t r).cells.items.toSubarray).size)=true
  rw [pos r yes]
  simp only [decide_eq_true_eq]
  simpa [Array.toSubarray,Subarray.size,Capacity.State.len] using bound
private theorem projected (yes : valid r) : Collection.value (item r) segment=(t r).position (k r) := by
  let v := (t r).cells.items.toSubarray
  change Value.slice v.array (v.start+index (item r) offset) (v.start+index (item r) offset+(t r).width.toNat)=_
  rw [pos r yes]
  simp [v,Array.toSubarray,Table.position,Table.first,Nat.add_mul]
theorem aligned : get.spec (item r)=row r := by
  have o : Table.part (t r) r.data.2=if valid r then some ((t r).position (k r)) else none := rfl
  simp only [get,Contract.spec,Contract.answer,Adapter.Diagram.eval,ok,success,refuse,row,o]
  by_cases h : valid r
  · simp only [h,decide_true,↓reduceIte,part_ r h]
    rw [←projected r h]; rfl
  · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte]; rfl
def row? := Delegate.lift (c:=get) Fixed.row item aligned
end Reader
end Fixed

end Vive.Core.Reference.Library.Collection
