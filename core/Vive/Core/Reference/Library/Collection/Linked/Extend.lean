-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer
import Vive.Core.Reference.Library.Collection.Linked.Chain

/-! Extending an arena appends unoccupied entries and zero link
    words. Every existing live segment keeps its physical addresses. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
open IndexedBuffer (extend extend_old)
@[simp] theorem amount (a : Array α) (v : α) (n : Nat) : (extend a n v).size=max a.size n := by simp [extend]; omega
@[simp] theorem already {a : Array α} (b : n≤a.size) (v : α) : extend (a : Array α) n v=a := by
  simp [extend,Nat.sub_eq_zero_of_le b]
@[simp] theorem vacant (rows : Array (Option Value)) (n : Nat) : Store.count (extend rows n none)=Store.count rows := by
  simp [extend,Store.count,List.filterMap_append]
namespace Arena
def grow (a : Arena) (words n : Nat) := {a with links:=extend a.links words 0, rows:=extend a.rows n none}
@[simp] theorem grow_count (a : Arena) (w n) : (a.grow w n).count=a.count := by simp [grow,count]
@[simp] theorem grow_cap (a : Arena) (w n) : (a.grow w n).cap=max a.cap n := by simp [grow,cap]
@[simp] theorem grow_same (a : Arena) (h : w≤a.links.size) (g : n≤a.rows.size) : a.grow w n=a := by
  simp [grow,already h,already g]
theorem grow_cell (a : Arena) (w n) (h : Link) : (a.grow w n).cell h=a.cell h := by
  unfold cell; by_cases z : h=0
  · simp [z]
  simp only [z,↓reduceIte,grow]
  by_cases live : slot h<a.rows.size
  · rw [extend_old _ _ live]
  · by_cases new : slot h<n
    · rw [IndexedBuffer.extend_new _ _ (by omega) new]; simp [getElem?_def,live]
    · simp only [getElem?_def,show ¬slot h<(extend a.rows n none).size by rw [amount]; omega,live,↓reduceDIte]
theorem grow_near (a : Arena) (w n) (q : a.near h b=some v) : (a.grow w n).near h b=some v := by
  have pos := (Array.getElem?_eq_some_iff.mp q).1
  simp only [grow,near,extend_old _ _ pos]; exact q
variable {a : Arena}
theorem At.grow (q : a.At p x last_) (w n) : (a.grow w n).At p x last_ :=
  ⟨q.valid,by rw [grow_cell,q.item],grow_near a w n q.before,grow_near a w n q.after⟩
theorem grow_chain (h : a.chain p xs q) (w n) : (a.grow w n).chain p xs q := by
  induction xs generalizing p with
  | nil => exact True.intro
  | cons x ys ih => exact ⟨h.1.grow w n,ih h.2⟩
theorem Represents.grow (h : a.Represents xs) (w n) : (a.grow w n).Represents xs :=
  ⟨h.front,h.back,h.distinct,grow_chain h.chain w n,by rw [grow_count,h.count],h.bounded⟩
end Arena
end Linked

end Vive.Core.Reference.Library.Collection
