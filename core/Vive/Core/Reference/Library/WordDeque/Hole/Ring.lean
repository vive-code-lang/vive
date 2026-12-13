-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Ends
import Vive.Core.Reference.Library.WordDeque.Hole.Width

/-! An image with a hole at logical position k encodes the same
    residents on either side. Moving a neighbor into the hole
    advances the vacancy while preserving that logical sequence. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

def adjacent (a b : Nat) := a+1=b ∨ b+1=a

namespace Ring
variable {v : Ring α}
def entry (v : Ring α) (k i : Nat) := if k = i then none else if i < k then v.items[i]? else v.items[i-1]?
def hole (v : Ring α) (k : Nat) : Image α := ⟨v.cap,v.len,fun p => v.entry k (v.offset p)⟩

theorem Valid.hole_read (h : v.Valid) (i : Nat) (lt : p < v.cap) : (v.hole i).cell (v.pos p) = v.entry i p := by
  simp [hole,h.index lt]
theorem Valid.vacancy_at (h : v.Valid) (lt : k < v.cap) : (v.hole k).cell (v.pos k) = none := by
  rw [h.hole_read _ lt,entry,if_pos rfl]

theorem neighbor (v : Ring α) (edge : adjacent a b) : v.entry a b = v.items[min a b]? := by
  rcases edge with rfl | rfl <;> simp [entry]; omega

theorem Valid.neighbor_live (h : v.Valid) (spare : v.len < v.cap) (a : i ≤ v.len) (b : j ≤ v.len)
    (adj : adjacent i j) : (v.hole i).cell (v.pos j) = some (v.get (min i j)) := by
  rw [h.hole_read _ (by omega),neighbor _ adj]
  apply get_eq; unfold adjacent at adj; omega

theorem hole_eq_spread (v : Ring α) (k) : v.hole k = v.spread 1 k := by
  apply congrArg (Image.mk v.cap v.len)
  funext i
  change v.entry k (v.offset i) = v.spaced 1 k (v.offset i)
  unfold entry spaced
  by_cases e : k = v.offset i
  · simp [e]
  · by_cases lt : v.offset i < k
    · simp [e,lt]
    · simp [e,lt,show ¬v.offset i < k+1 by omega]

theorem Valid.moving_hole (h : v.Valid) (a : i < v.cap) (b : j < v.cap) (adj : adjacent i j) :
    ((v.hole i).move (v.pos j) (v.pos i)).storage = (v.hole j).storage := by
  rw [hole_eq_spread,hole_eq_spread]
  rcases adj with rfl | rfl
  · exact h.gap_right (Nat.zero_lt_one) b
  · exact h.gap_left (Nat.zero_lt_one) a

def insert (v : Ring α) (i : Nat) (x : α) := {v with items := v.items.insertIdx i x}
def erase (v : Ring α) (i : Nat) := {v with items := v.items.eraseIdx i}
@[simp] theorem insert_cap (v : Ring α) (i x) : (v.insert i x).cap = v.cap := rfl
@[simp] theorem erase_cap (v : Ring α) (i) : (v.erase i).cap = v.cap := rfl
theorem insert_len (h : i ≤ v.len) : (v.insert i x).len = v.len+1 := by
  change i ≤ v.items.length at h
  exact List.length_insertIdx_of_le_length h x
theorem erase_len (h : i < v.len) : (v.erase i).len = v.len-1 := by
  change i < v.items.length at h
  exact List.length_eraseIdx_of_lt h
theorem Valid.insert (h : v.Valid) (spare : v.len < v.cap) (ok : i ≤ v.len) (w) : (v.insert i w).Valid :=
  ⟨h.fits,h.head,by rw [insert_len ok,insert_cap]; omega⟩
theorem Valid.erase (h : v.Valid) (ok : i < v.len) : (v.erase i).Valid :=
  ⟨h.fits,h.head,by rw [erase_len ok,erase_cap]; have := h.bound; omega⟩

theorem Valid.filling_hole (h : v.Valid) (at_ : i ≤ v.len) (spare : v.len < v.cap) (x) :
    ((v.hole i).put (v.pos i) x).storage = (v.insert i x).image.storage := by
  apply h.same
  · rfl
  · rfl
  · exact (insert_len at_).symm
  intro k lt
  rw [Image.put,h.written (by omega) lt,h.hole_read _ lt]
  change _ = (v.items.insertIdx i x)[v.offset (v.pos k)]?
  rw [h.index lt,List.getElem?_insertIdx]
  have ok : i ≤ v.items.length := at_
  by_cases same : i = k
  · subst k; simp [ok]
  · simp [entry,same,Ne.symm same,ok]

theorem Valid.erased (h : v.Valid) (at_ : i < v.len) :
    (v.image.take (v.pos i)).storage = ((v.erase i).hole i).storage := by
  apply h.same
  · rfl
  · rfl
  · exact (erase_len at_).symm
  intro k lt
  rw [h.taken (Nat.lt_of_lt_of_le at_ h.bound) lt,h.indexed lt]
  change _ = (v.erase i).entry i (v.offset (v.pos k))
  rw [h.index lt,entry]
  by_cases eq : i = k
  · simp [eq]
  by_cases le : k < i
  · simp [eq,le,Ring.erase,List.getElem?_eraseIdx]
  · have pred : ¬k-1 < i := by omega
    simp [eq,le,Ring.erase,List.getElem?_eraseIdx,pred,show k-1+1=k by omega]
end Ring

end Vive.Core.Reference.Library.WordDeque
