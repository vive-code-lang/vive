-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Suffix
import Vive.Core.Reference.Library.Sparse.Occupancy

/-! Removing or replacing a resident updates only its physical bucket
    and the sparse count. The replacement can be an arbitrary value. -/
namespace Vive.Core.Reference.Library.MapScan.Table
open Sparse
variable {t : Table} {i : Nat}
def put (t : Table) (i : Nat) (v : Option Pair) : Table :=
  ⟨t.entries.set! i v,t.mask,by simpa [Array.set!_eq_setIfInBounds] using t.fits⟩
@[simp] theorem put_width (t : Table) (i v) : (t.put i v).width=t.width := by
  simp [width,put,Array.set!_eq_setIfInBounds]
theorem later (t : Table) (v) (lt : i<j) : (t.put i v).items j=t.items j := by
  simp only [items,put,Array.set!_eq_setIfInBounds,Array.toList_setIfInBounds,List.drop_set_of_lt lt]
theorem placed (h : t.item i=some k) : t.entries[i]?=some (some k) := by
  unfold item at h;cases a:t.entries[i]? <;> simp_all
theorem put_cells (t : Table) (i v) :
    (t.put i v).cells=t.cells.set! i (v.map Pair.bucket) := by
  simp [put,cells,Array.set!_eq_setIfInBounds]
theorem vacated (h : t.item i=some k) : (t.put i none).cells[i]?=some none := by
  have lt : i<t.cells.size := by simpa [cells] using (Array.getElem?_eq_some_iff.mp (placed h)).choose
  simp [put_cells,Array.set!_eq_setIfInBounds,lt]
theorem taken (h : t.item i=some k) :
    (t.put i none).row=.indexed (t.len-1) (t.cells.set! i none) := by
  have n : (t.put i none).len+1=t.len := Occupancy.remove (placed h)
  rw [row,put_cells,show (t.put i none).len=t.len-1 by omega];rfl
theorem restored (h : t.item i=some k) (v : Pair) :
    Value.indexed ((t.put i none).len+1) ((t.put i none).cells.set! i v.bucket)=(t.put i (some v)).row := by
  have n : (t.put i none).len+1=t.len := Occupancy.remove (placed h)
  have eq : (t.put i (some v)).len=t.len := Occupancy.replace (placed h) v
  rw [n,row,eq,put_cells,put_cells];simp [Array.set!_eq_setIfInBounds]
theorem unchanged (h : t.item i=some k) : t.put i (some k)=t := by
  simp only [put,Occupancy.self (placed h)]
end Vive.Core.Reference.Library.MapScan.Table
