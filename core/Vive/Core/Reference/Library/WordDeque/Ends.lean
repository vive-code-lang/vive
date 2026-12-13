-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Index

/-! A pop removes one logical endpoint. Advancing the head after a
    front pop leaves the physical positions of every survivor intact. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

inductive Side where | front | back
  deriving DecidableEq
def Side.all : List Side := [.front,.back]
def Side.name : Side → String | .front => "front" | .back => "back"

namespace Ring
variable {v : Ring α} {s : Side}

def last (v : Ring α) := v.len-1
def endIndex (v : Ring α) : Side → Nat | .front => 0 | .back => v.last
def observed (v : Ring α) : Side → Option α | .front => v.items.head? | .back => v.items.getLast?
def shortened (v : Ring α) : Side → Ring α
  | .front => v.shift 1 v.items.tail
  | .back => {v with items := v.items.dropLast}
def pop (v : Ring α) (s : Side) := if v.len = 0 then v else v.shortened s

theorem end_live (h : v.len ≠ 0) (s : Side) : v.endIndex s < v.len := by cases s <;> simp [endIndex,last] <;> omega
theorem observe_eq (v : Ring α) (s : Side) : v.observed s = v.items[v.endIndex s]? := by
  cases s
  · exact List.head?_eq_getElem?
  · exact List.getLast?_eq_getElem?

theorem empty_observation (z : v.len = 0) (s : Side) : v.observed s = none := by
  have eq : v.items = [] := List.length_eq_zero_iff.mp z
  rw [observe_eq,eq]; rfl
theorem live_observation (z : v.len ≠ 0) (s : Side) : v.observed s = some (v.get (v.endIndex s)) :=
  (observe_eq v s).trans (get_eq (end_live z s))

@[simp] theorem short_cap (v : Ring α) (s) : (v.shortened s).cap = v.cap := by cases s <;> rfl
@[simp] theorem short_len (v : Ring α) (s) : (v.shortened s).len = v.len-1 := by
  cases s <;> simp [shortened,shift,len]
@[simp] theorem pop_cap (v : Ring α) (s) : (v.pop s).cap = v.cap := by unfold pop; split <;> simp
@[simp] theorem pop_len (v : Ring α) (s) : (v.pop s).len = v.len-1 := by unfold pop; split <;> simp_all

theorem Valid.next_head (h : v.Valid) (lt : 0 < v.cap) :
    v.pos 1 = if v.head+1 = v.cap then 0 else v.head+1 := by
  have eq := h.step lt
  simpa [h.pos_zero,Cycle.next] using eq.symm

theorem Valid.shortened (h : v.Valid) (nz : v.len ≠ 0) (s : Side) : (v.shortened s).Valid := by
  have full := h.bound
  refine ⟨by simpa using h.fits,?_,by simp; omega⟩
  cases s
  · exact h.headed (by omega)
  · exact h.head
theorem Valid.pop (h : v.Valid) (s : Side) : (v.pop s).Valid := by
  unfold Ring.pop; split
  · exact h
  · rename_i z; exact h.shortened z s

theorem pop_front (v : Ring α) : (v.pop .front).items = v.items.tail := by
  unfold pop; split
  · rename_i z; simp [List.length_eq_zero_iff.mp z]
  · rfl
theorem pop_back (v : Ring α) : (v.pop .back).items = v.items.dropLast := by
  unfold pop; split
  · rename_i z; simp [List.length_eq_zero_iff.mp z]
  · rfl

private theorem cut_front (h : v.Valid) (idx : i < v.cap) :
    (v.shortened .front).image.cell (v.pos i) = if 0 = i then none else v.items[i]? := by
  have positive : 1 ≤ v.cap := by omega
  rw [shortened,h.shifted positive idx,List.getElem?_tail]
  cases i with
  | zero =>
    have large : ¬ (Cycle.distance v.cap 1 0)+1 < v.items.length := by
      have bound : v.items.length ≤ v.cap := h.bound
      simp [Cycle.distance]; omega
    rw [getElem?_neg v.items _ large]; rfl
  | succ i => simp [Cycle.distance]

private theorem cut_back (h : v.Valid) (idx : i < v.cap) :
    (v.shortened .back).image.cell (v.pos i) = if v.last = i then none else v.items[i]? := by
  change v.items.dropLast[v.offset (v.pos i)]? = _
  rw [h.index idx,List.getElem?_dropLast]
  unfold last len
  by_cases at_ : v.items.length-1 = i
  · simp [at_]
  · by_cases live : i < v.items.length-1
    · simp [at_,live]
    · have far : ¬i < v.items.length := by omega
      simp [at_,live,Nat.le_of_not_gt far]

theorem Valid.popped (h : v.Valid) (nz : v.len ≠ 0) (s : Side) :
    (v.image.take (v.pos (v.endIndex s))).storage = (v.shortened s).image.storage := by
  have idx := Nat.lt_of_lt_of_le (end_live nz s) h.bound
  apply h.same rfl (short_cap v s) (short_len v s).symm
  intro i lt
  rw [h.taken idx lt,h.indexed lt]
  cases s
  · exact (cut_front h lt).symm
  · exact (cut_back h lt).symm
end Ring

end Vive.Core.Reference.Library.WordDeque
