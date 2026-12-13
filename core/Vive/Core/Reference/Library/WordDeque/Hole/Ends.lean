-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Hole.Ring

/-! An endpoint vacancy is already present in the spare storage.
    Changing its logical coordinate adjusts the head at the front
    and preserves it at the back. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Ring
variable {v : Ring α}

def prior (v : Ring α) := v.pos (v.cap-1)
def forward (v : Ring α) := v.shift 1 v.items
def backward (v : Ring α) := v.shift (v.cap-1) v.items
def expand (v : Ring α) : Side → Ring α | .front => v.backward | .back => v
def contract (v : Ring α) : Side → Ring α | .front => v.forward | .back => v
def holeIndex (v : Ring α) : Side → Nat | .front => 0 | .back => v.len
theorem hole_le (v : Ring α) (side) : v.holeIndex side ≤ v.len := by cases side <;> simp [holeIndex]
theorem Valid.forward (h : v.Valid) (nz : v.cap > 0) : v.forward.Valid := h.shift nz h.bound
theorem Valid.backward (h : v.Valid) : v.backward.Valid := h.shift (Nat.sub_le ..) h.bound
theorem Valid.expand (h : v.Valid) (s) : (v.expand s).Valid := by cases s <;> first | exact h.backward | exact h
theorem Valid.contract (h : v.Valid) (nz : v.cap > 0) (s) : (v.contract s).Valid := by cases s <;> first | exact h.forward nz | exact h

@[simp] theorem expand_items (v : Ring α) (s) : (v.expand s).items = v.items := by cases s <;> rfl
@[simp] theorem contract_items (v : Ring α) (s) : (v.contract s).items = v.items := by cases s <;> rfl
@[simp] theorem expand_len (v : Ring α) (s) : (v.expand s).len = v.len := by cases s <;> rfl
@[simp] theorem contract_len (v : Ring α) (s) : (v.contract s).len = v.len := by cases s <;> rfl
@[simp] theorem expand_cap (v : Ring α) (s) : (v.expand s).cap = v.cap := by cases s <;> rfl
@[simp] theorem contract_cap (v : Ring α) (s) : (v.contract s).cap = v.cap := by cases s <;> rfl

theorem Valid.prior (h : v.Valid) (lt : 0 < v.cap) :
    v.prior = (if v.head = 0 then v.cap else v.head) - 1 := by
  have := h.inside lt
  unfold Ring.prior pos Cycle.after
  split <;> split <;> omega

theorem Valid.undo (h : v.Valid) (lt : 0 < v.cap) : v.backward.forward = v := by
  change {v with head := Cycle.after v.cap v.prior 1} = v
  have eq : Cycle.after v.cap v.prior 1 = v.head := by
    rw [h.prior lt]
    have := h.inside lt
    unfold Cycle.after; split <;> split <;> omega
  rw [eq]

private theorem back (v : Ring α) : (v.hole v.len).storage = v.image.storage := by
  apply Image.congr_storage
  · rfl
  · rfl
  intro p _
  change v.entry v.len (v.offset p) = v.items[v.offset p]?
  unfold entry
  by_cases ok : v.offset p < v.len
  · simp [ok,show v.len ≠ v.offset p by omega]
  · rw [if_neg ok]
    have large : v.items.length ≤ v.offset p := Nat.le_of_not_gt ok
    by_cases same : v.len = v.offset p
    · simp [same,large]
    · have far : v.items.length ≤ v.offset p-1 := by unfold len at same; omega
      rw [if_neg same,getElem?_neg v.items (v.offset p-1) (Nat.not_lt.mpr far),
        getElem?_neg v.items (v.offset p) (Nat.not_lt.mpr large)]

private theorem front (h : v.Valid) (space : v.len < v.cap) : (v.hole 0).storage = v.forward.image.storage := by
  apply h.same
  · rfl
  · rfl
  · rfl
  intro p lt
  rw [h.hole_read _ lt,forward,h.shifted (by omega) lt,entry]
  cases p with
  | zero =>
    have small : v.items.length ≤ v.cap-1 := by unfold len at space; omega
    simp [Cycle.distance,small]
  | succ j => simp [Cycle.distance]

theorem Valid.close (h : v.Valid) (spare : v.len < v.cap) (s : Side) :
    (v.hole (v.holeIndex s)).storage = (v.contract s).image.storage := by
  cases s
  · exact front h spare
  · exact back v

theorem Valid.expand_storage (h : v.Valid) (spare : v.len < v.cap) (s : Side) :
    ((v.expand s).hole (v.holeIndex s)).storage = v.image.storage := by
  cases s
  · exact (front h.backward spare).trans (congrArg (fun v : Ring α => v.image.storage) (h.undo (by omega)))
  · exact back v
end Ring

end Vive.Core.Reference.Library.WordDeque
