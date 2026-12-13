-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Order

/-! Track both the logical list cut and the physical head displacement.
    A full ring rotates through its head alone, while sparse unit
    turns compose to the same final logical cut. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Rotate
open Adapter

def turn (q : Operation) (v : Ring α) (k : Nat) := v.shift (q.cut v.cap k) (order q v.items k)
def one (q : Operation) (v : Ring α) := turn q v 1
variable {v : Ring α}
@[simp] theorem length (q : Operation) (v : Ring α) (k) : (turn q v k).len = v.len := order_len ..
@[simp] theorem cap (q : Operation) (v : Ring α) (k) : (turn q v k).cap = v.cap := rfl
@[simp] theorem size (q : Operation) (v : Ring α) : (one q v).len = v.len := length ..
@[simp] theorem width (q : Operation) (v : Ring α) : (one q v).cap = v.cap := rfl
theorem head (q : Operation) (v : Ring α) (n) : (turn q v n).head = v.pos (q.cut v.cap n) := rfl
theorem valid (q : Operation) (h : v.Valid) (le : k ≤ v.len) : (turn q v k).Valid := by
  have idx : q.cut v.cap k ≤ v.cap := by
    cases q
    · exact Nat.le_trans le h.bound
    · exact Nat.sub_le ..
  exact h.shift idx (by rw [order_len]; exact h.bound)

private theorem ident (q : Operation) (h : v.Valid) : v.pos (q.cut v.cap 0) = v.head := by
  cases q
  · exact h.pos_zero
  · unfold Operation.cut Ring.pos Cycle.after; dsimp only; split <;> omega
theorem zero (q : Operation) (h : v.Valid) : turn q v 0 = v := by
  rw [turn,order_zero,Ring.shift,ident q h]

private theorem twice (q : Operation) (h : v.Valid) (lt : n < v.len) :
    (one q v).pos (q.cut v.cap n) = v.pos (q.cut v.cap (n+1)) := by
  have hlt := Nat.lt_of_lt_of_le lt h.bound
  have hhd := h.inside (by omega)
  change Cycle.after v.cap (v.pos (q.cut v.cap 1)) (q.cut v.cap n) = _
  cases q <;> simp only [Operation.cut] <;> unfold Ring.pos Cycle.after <;> split <;> split <;> split <;> omega

theorem steps (q : Operation) (h : v.Valid) (lt : n < v.len) : turn q (one q v) n = turn q v (n+1) := by
  change Ring.mk v.cap ((one q v).pos (q.cut v.cap n)) (order q (order q v.items 1) n) = _
  rw [twice q h lt,advance q v.items lt]; rfl

private theorem original (xs : List β) (d : n ≤ xs.length) (lt : i < xs.length) :
    (cut xs n)[Cycle.distance xs.length n i]? = xs[i]? := by
  rw [atIndex xs d]
  unfold Cycle.distance
  by_cases a : n ≤ i
  · rw [if_pos a,if_pos (by omega),Nat.add_sub_of_le a]
  · rw [if_neg a,if_neg (by omega),if_pos (by omega),show xs.length+i-n-(xs.length-n)=i by omega]

theorem full (h : v.Valid) (all : v.cap = v.len) (n : Nat) (lt : n ≤ v.len) :
    (turn .left v n).image.storage = v.image.storage := by
  apply h.same
  · rfl
  · rfl
  · exact length ..
  intro i idx
  rw [h.indexed idx]
  change (v.shift n (cut v.items n)).image.cell (v.pos i) = _
  rw [h.shifted (by omega) idx,all]
  exact original v.items lt (show i < v.len by omega)

def src (v : Ring α) : Operation → Nat | .left => 0 | .right => v.len-1
def dst (v : Ring α) : Operation → Nat | .left => v.len | .right => v.cap-1
def fromPos (q : Operation) (v : Ring α) := v.pos (src v q)
def toPos (q : Operation) (v : Ring α) := v.pos (dst v q)

theorem origin (q : Operation) (active : 0 < v.len) : src v q < v.len := by cases q <;> simp [src] <;> omega
theorem space (q : Operation) (spare : v.len < v.cap) : v.len ≤ dst v q ∧ dst v q < v.cap := by cases q <;> simp [dst] <;> omega
theorem start (h : v.Valid) : fromPos .left v = v.head := h.pos_zero
theorem end_ (v : Ring α) : toPos .right v = v.prior := rfl
theorem prev (h : v.Valid) (pos : 0 < v.len) : Cycle.after v.cap v.prior v.len = fromPos .right v := by
  have bound := h.bound
  have head := h.inside (by omega)
  unfold fromPos src Ring.prior Ring.pos Cycle.after
  dsimp only; split <;> split <;> split <;> omega

end Rotate

end Vive.Core.Reference.Library.WordDeque
