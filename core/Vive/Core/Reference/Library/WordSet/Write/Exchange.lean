-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Erase

/-! Equal contents may name different allocations. A hit replaces
    one resident in place, retaining the original chain and free list. -/
namespace Vive.Core.Reference.Library.WordSet.Exchange
variable {K : Type} [Key K] [DecidableEq K] {t : Table K} {k : K} {i : Nat}

def table (t : Table K) (old fresh : K) (i : Nat) :=
  {t with slots:=Cells.put (erase t old).slots i fresh}

theorem spare (v : t.Valid) (h : place? t k=some i) : Cells.spare (erase t k).slots i := by
  have lt := (List.getElem?_eq_some_iff.mp (hit v h)).choose
  left
  rw [replaced h]
  change (Cells.erase t.slots i)[i]?=some none
  rw [Cells.at_erase lt,if_pos rfl]

theorem row (v : t.Valid) (h : place? t k=some i) (fresh : K) :
    (table t k fresh i).row=(t.row.take i).put i fresh := by
  change image (Cells.put (erase t k).slots i fresh) t.cap=_
  rw [Cells.image_put (spare v h),←returned v h]
  simp only [Table.row,cap_erase]

theorem slots (v : t.Valid) (h : place? t k=some i) (fresh : K) (j : Nat) :
    (table t k fresh i).slots[j]?=if j=i then some (some fresh) else t.slots[j]? := by
  have lt := (List.getElem?_eq_some_iff.mp (hit v h)).choose
  change (Cells.put (erase t k).slots i fresh)[j]?=_
  rw [Cells.at_put (spare v h),replaced h]
  change (if j=i then _ else (Cells.erase t.slots i)[j]?)=_
  rw [Cells.at_erase lt]
  split <;> rfl

theorem top (v : t.Valid) (h : place? t k=some i) (fresh : K) :
    (table t k fresh i).top=t.top := by
  have inside : i<t.top := (List.getElem?_eq_some_iff.mp (hit v h)).choose
  change (Cells.put (erase t k).slots i fresh).length=_
  rw [Cells.put_size,show (erase t k).slots.length=t.top from top_erase ..,if_neg (Nat.ne_of_lt inside)]

theorem added (v : t.Valid) (h : place? t k=some i) (fresh : K) :
    Added (erase t k).items (table t k fresh i).items fresh := Cells.added (spare v h) _

theorem members (v : t.Valid) (h : place? t k=some i) (fresh x : K) :
    x∈(table t k fresh i).items ↔ x=fresh ∨ x∈t.items ∧ x≠k := by
  rw [(added v h fresh).mem,erased_members v]

theorem valid (v : t.Valid) (h : place? t k=some i) {fresh : K}
    (digest : Key.digest fresh=Key.digest k) (uniq : fresh∈t.items → fresh=k) :
    (table t k fresh i).Valid := by
  let next := table t k fresh i
  refine ⟨v.fits,by rw [top v h];exact v.extent,?_,?_⟩
  · apply (added v h fresh).unique.mpr
    exact ⟨(erased v k).unique,fun x =>
      let m := (erased_members v k fresh).mp x
      m.2 (uniq m.1)⟩
  · have keep : placeAt t.cap next.slots=placeAt t.cap t.slots := by
      funext j
      unfold placeAt next
      rw [slots v h]
      by_cases e : j=i
      · subst j;rw [if_pos rfl,hit v h];simp [bucket,digest]
      · rw [if_neg e]
    change t.forest.Valid (placeAt t.cap next.slots)
    rw [keep];exact v.paths
end Vive.Core.Reference.Library.WordSet.Exchange
