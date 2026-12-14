-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Model
import Vive.Core.Reference.Library.SetScan.Visit

/-! Reify the typed set as the sparse row used by its slot cursor.
    Capacity beyond the high water mark consists of vacant slots. -/
namespace Vive.Core.Reference.Library.WordSet.Table
open WordDeque (Resident Image)
variable {K : Type} [Key K] {t : Table K}

def physical (t : Table K) (v : t.Valid) : SetScan.Table where
  slots := t.slots.map (Option.map Resident.value)
  reserve := t.cap-t.top
  dir := t.dir.owner
  mask := mask t.cap
  free := t.links vacant
  fits := by rw [List.length_map];exact Nat.lt_of_le_of_lt v.extent (cap_fit v.fits)

@[simp] theorem physical_top (v : t.Valid) : (t.physical v).top=t.top := List.length_map ..
private theorem mapped (xs : Cells K) :
    (xs.map (Option.map Resident.value)).filterMap id=(values xs).map Resident.value := by
  induction xs with
  | nil => rfl
  | cons k xs ih => cases k <;> simp_all [values]
@[simp] theorem physical_len (v : t.Valid) : (t.physical v).count=t.len := by
  unfold SetScan.Table.count physical;rw [mapped,List.length_map];rfl

private theorem backing (v : t.Valid) : (t.physical v).backing=t.row.cells := by
  have fit := v.extent
  have size : (t.physical v).backing.size=t.cap := by
    simp only [SetScan.Table.backing,physical,List.size_toArray,List.length_append,List.length_map,List.length_replicate]
    change t.top+(t.cap-t.top)=t.cap;omega
  apply Array.ext
  · rw [size,Image.size];rfl
  · intro i a b
    have inside : i<t.row.cap := by simpa using b
    apply Option.some.inj
    rw [←getElem?_pos (t.physical v).backing i a,←getElem?_pos t.row.cells i b,t.row.read _ inside,SetScan.Table.backing,List.getElem?_toArray]
    change (t.slots.map (Option.map Resident.value)++List.replicate (t.cap-t.top) none)[i]?=
      some (t.slots[i]?.join.map Resident.value)
    by_cases live : i<t.slots.length
    · rw [List.getElem?_append_left (by simpa using live),List.getElem?_map,getElem?_pos t.slots i live];rfl
    · have room : i-t.slots.length<t.cap-t.top := by rw [size] at a;unfold top;omega
      rw [List.getElem?_append_right (by simp;omega),List.length_map,getElem?_neg t.slots i live]
      simp [room]

theorem physical_owner (v : t.Valid) : (t.physical v).owner=t.owner := by
  rw [SetScan.Table.owner,SetScan.Table.storage,physical_len,physical_top,backing];rfl
end Vive.Core.Reference.Library.WordSet.Table
