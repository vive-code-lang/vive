-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Ends

/-! Exchange two logical positions through one temporary gap. The
    same intermediate state implements swap-removal by closing
    the reduced ring while its endpoint is vacant. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Ring
variable {v : Ring α}
def swap (v : Ring α) (a b : Nat) := {v with items := (v.items.set a (v.get b)).set b (v.get a)}
def gap (v : Ring α) (a b : Nat) := (v.swap a b).image.take (v.pos b)
def swapRemove (v : Ring α) (s : Side) (i : Nat) := (v.swap i (v.endIndex s)).shortened s

@[simp] theorem swap_len (v : Ring α) (a b) : (v.swap a b).len = v.len := by simp [swap,len]
@[simp] theorem swap_cap (v : Ring α) (a b) : (v.swap a b).cap = v.cap := rfl
@[simp] theorem swap_head (v : Ring α) (a b) : (v.swap a b).head = v.head := rfl
@[simp] theorem swap_pos (v : Ring α) (a b i) : (v.swap a b).pos i = v.pos i := rfl
@[simp] theorem swap_end (v : Ring α) (a b s) : (v.swap a b).endIndex s = v.endIndex s := by cases s <;> simp [endIndex,last]
theorem Valid.swap (h : v.Valid) (a b : Nat) : (v.swap a b).Valid :=
  ⟨h.fits,h.head,by simpa using h.bound⟩
theorem Valid.swapRemove (h : v.Valid) (i : Nat) (nz : v.len ≠ 0) (s : Side) : (v.swapRemove s i).Valid :=
  (h.swap i (v.endIndex s)).shortened (by simpa) s

theorem swapped (a : i < v.len) (b : j < v.len) (k : Nat) :
    (v.swap i j).items[k]? = if j = k then some (v.get i) else if i = k then some (v.get j) else v.items[k]? := by
  change i < v.items.length at a
  change j < v.items.length at b
  by_cases end_ : j = k
  · subst k; simp [swap,b]
  · by_cases hit : i = k
    · subst k; simp [swap,end_,a]
    · simp [swap,end_,hit]

theorem swap_self (v : Ring α) (h : i < v.len) : v.swap i i = v := by
  unfold swap
  have same : v.items.set i (v.get i) = v.items := by
    unfold get; rw [getElem?_pos v.items i h]; simp
  rw [same,same]

theorem Valid.swapped (h : v.Valid) (a : i < v.len) (b : j < v.len) (lt : k < v.cap) :
    (v.swap i j).image.cell (v.pos k) =
      if j = k then some (v.get i) else if i = k then some (v.get j) else v.items[k]? := by
  exact ((h.swap i j).indexed lt).trans (Ring.swapped a b k)

theorem Valid.gap (h : v.Valid) (a : i < v.len) (b : j < v.len) (ne : i ≠ j) :
    ((v.image.take (v.pos i)).move (v.pos j) (v.pos i)).storage = (v.gap i j).storage := by
  have x := Nat.lt_of_lt_of_le a h.bound
  have y := Nat.lt_of_lt_of_le b h.bound
  unfold Ring.gap
  apply h.same rfl rfl (show v.len-1 = (v.swap i j).len-1 by rw [swap_len])
  intro k lt
  rw [h.moved y x lt,h.taken x y,h.taken x lt,h.taken y lt,h.swapped a b lt,h.indexed lt,h.live b]
  by_cases u : i = k <;> by_cases w : j = k <;> simp_all

theorem Valid.filled (h : v.Valid) (a : i < v.len) (b : j < v.len) :
    ((v.gap i j).put (v.pos j) (v.get i)).storage = (v.swap i j).image.storage := by
  have l := Nat.lt_of_lt_of_le b h.bound
  have positive : 0 < (v.swap i j).len := by rw [swap_len]; omega
  unfold Image.put Ring.gap
  apply h.same rfl rfl (show (v.swap i j).len-1+1 = (v.swap i j).len by omega)
  intro k lt
  rw [h.written l lt,h.taken l lt,h.swapped a b lt]
  split <;> rfl

theorem Valid.edge (h : v.Valid) (a : i < v.len) (s : Side) :
    (v.gap i (v.endIndex s)).storage = (v.swapRemove s i).image.storage := by
  have nz : (v.swap i (v.endIndex s)).len ≠ 0 := by rw [swap_len]; omega
  simpa [Ring.gap,Ring.swapRemove] using (h.swap i (v.endIndex s)).popped nz s
end Ring

end Vive.Core.Reference.Library.WordDeque
