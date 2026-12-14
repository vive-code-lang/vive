-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Rehash.Cursor

/-! Each dense step changes only the directory. Compaction
    takes one resident key and puts it at the next dense
    index, keeping the unread suffix and the built prefix. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash
variable {K : Type} [Key K]

open WordDeque (Image)
theorem extend (t : Table K) (h : t.Valid) (n) : t.row.extend n=image t.slots n := by
  unfold Image.extend Table.row image; congr 1; funext i
  by_cases lt : i<t.cap
  · simp [lt]
  · have size : t.slots.length ≤ i := Nat.le_trans h.extent (Nat.le_of_not_gt lt)
    simp [lt,getElem?_neg t.slots i (Nat.not_lt.mpr size)]
theorem began (x : Input K) (d h s) :
    (begin_ x d h s).orig = if d then x.t.row.extend x.cap else x.t.row := by
  cases d
  · rfl
  · rw [extend _ x.valid]; rfl
namespace Cursor
theorem denseNext (x : Cursor true K) (h : x.todo=some k::xs) (s) : (x.shift h s).orig=x.orig := by
  have v : Building x.acc (some k::xs) := h ▸ x.valid
  change image ((add x.acc (some k)).slots++xs) x.src.cap=image (x.acc.slots++x.todo) x.src.cap
  rw [v.slots,List.append_assoc,h]; rfl
theorem holeNext (x : Cursor false K) (h : x.todo=none::xs) (s) : (x.shift h s).orig=x.orig := by
  change image (pad (x.i+1) xs) x.src.t.cap = image (pad x.i x.todo) x.src.t.cap
  rw [h,pad_]
theorem taken (x : Cursor false K) (h : x.todo=some k::xs) (s) : (x.shift h s).orig=x.orig.take x.i := by
  change image (pad (x.i+1) xs) x.src.t.cap=(image (pad x.i x.todo) x.src.t.cap).take x.i
  rw [h]
  let t := pad x.i (some k::xs)
  have cell : t[x.i]?=some (some k) := by simp [t,pad,List.getElem?_append]
  have del := Cells.image_erase cell x.src.t.cap
  have same : Cells.erase t x.i=pad (x.i+1) xs := by
    rw [←pad_]; simp [Cells.erase,t,pad,List.set_append]
  rwa [same] at del

theorem put (x : Cursor d K) (h : x.todo=some k::xs) (s) :
    (x.shift h s).acc.row=x.acc.row.put x.acc.top k := by
  change (Supply.table x.acc k true).row=_
  rw [Supply.target x.valid.valid,x.index]
theorem top (x : Cursor d K) (h : x.todo=some k::xs) (s) : (x.shift h s).acc.top=x.acc.top+1 := by
  have k : Building x.acc (some k::xs) := h ▸ x.valid
  exact k.extent
theorem meta (x : Cursor d K) (h : x.todo=some k::xs) (s) :
    (x.shift h s).acc.dir.owner=(Supply.prepend x.acc k).owner := Supply.built ..
theorem clear (x : Cursor false K) (e : x.todo=[]) : x.orig.count=0 := by
  change (values (pad x.i x.todo)).length=0
  simp [e,values,pad]
theorem kept (x : Cursor true K) (e : x.todo=[]) : x.orig=x.acc.row := by
  change image (x.acc.slots++x.todo) x.src.cap=image x.acc.slots x.acc.cap
  rw [e,List.append_nil,x.same]
theorem last (x : Cursor true K) (e : x.todo=[]) : x.acc.top=x.src.t.top := by
  rw [(x.full rfl).2.1,←x.extent,e]; rfl
end Cursor

end Vive.Core.Reference.Library.WordSet.Rehash
