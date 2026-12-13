-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Index

/-! A gap in a logical interval may straddle the physical boundary.
    Removing or filling its next slot advances an endpoint while
    the remaining residents stay at their original circular positions. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Ring
variable {v : Ring α}

def retain (v : Ring α) (n : Nat) := {v with items := v.items.take n}
@[simp] theorem prefix_len (v : Ring α) (n) : (v.retain n).len = min n v.len := List.length_take ..
theorem Valid.retain (h : v.Valid) (n) : (v.retain n).Valid :=
  ⟨h.fits,h.head,by rw [prefix_len]; exact Nat.le_trans (Nat.min_le_right ..) h.bound⟩
theorem whole (h : v.len ≤ n) : v.retain n = v := by unfold retain; rw [List.take_of_length_le h]

def gapAt (v : Ring α) (a b : Nat) : Image α :=
  ⟨v.cap,v.len-(b-a),fun p => if a ≤ v.offset p ∧ v.offset p < b then none else v.image.cell p⟩

@[simp] theorem no_gap (v : Ring α) (a) : v.gapAt a a = v.image := by
  unfold gapAt
  simp only [Nat.sub_self,Nat.sub_zero]
  apply congrArg (Image.mk v.cap v.len); funext p
  split <;> first | rfl | omega

theorem Valid.gap_at (h : v.Valid) (a b : Nat) (lt : i < v.cap) :
    (v.gapAt a b).cell (v.pos i) = if a ≤ i ∧ i < b then none else v.items[i]? := by
  simp [gapAt,h.index lt,h.indexed lt]
theorem Valid.suffix_gap (h : v.Valid) (le : a ≤ v.len) :
    (v.gapAt a v.len).storage = (v.retain a).image.storage := by
  apply h.same
  · rfl
  · rfl
  · change v.len-(v.len-a) = (v.retain a).len
    rw [prefix_len]; omega
  intro i lt
  rw [h.gap_at _ _ lt]
  change _ = (v.items.take a)[v.offset (v.pos i)]?
  rw [h.index lt,List.getElem?_take]
  by_cases small : i < a
  · simp [small,Nat.not_le.mpr small]
  · by_cases live : i < v.len
    · simp [small,Nat.le_of_not_gt small,live]
    · have miss : v.items[i]? = none := getElem?_neg _ _ live
      simp [small,miss]

theorem Valid.gap_next (h : v.Valid) (lt : b < v.len) :
    (v.gapAt a b).cell (v.pos b) = some (v.get b) := by
  rw [h.gap_at _ _ (Nat.lt_of_lt_of_le lt h.bound),if_neg (by omega),get_eq lt]
theorem Valid.gap_empty (h : v.Valid) (inside : a < b) (lt : a < v.cap) :
    (v.gapAt a b).cell (v.pos a) = none := by rw [h.gap_at _ _ lt,if_pos (by omega)]

theorem Valid.open_gap (h : v.Valid) (le : a ≤ b) (live : b < v.len) :
    ((v.gapAt a b).take (v.pos b)).storage = (v.gapAt a (b+1)).storage := by
  apply h.same
  · rfl
  · rfl
  · change v.len-(b-a)-1 = v.len-(b+1-a); omega
  · intro i lt
    rw [h.taken (Nat.lt_of_lt_of_le live h.bound) lt,h.gap_at _ _ lt,h.gap_at _ _ lt]
    split <;> split <;> first | rfl | omega | split <;> first | rfl | omega

theorem Valid.fill_gap (h : v.Valid) (le : a < b) (live : b ≤ v.len) :
    ((v.gapAt a b).put (v.pos a) (v.get a)).storage = (v.gapAt (a+1) b).storage := by
  apply h.same
  · rfl
  · rfl
  · change v.len-(b-a)+1 = v.len-(b-(a+1)); omega
  · intro i lt
    rw [Image.put,h.written (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le le live) h.bound) lt,h.gap_at _ _ lt,h.gap_at _ _ lt]
    by_cases eq : a = i
    · subst i; rw [if_pos rfl,if_neg (show ¬(a+1 ≤ a ∧ a < b) by omega),get_eq (by omega)]
    · rw [if_neg eq]; split <;> split <;> first | rfl | omega

end Ring

end Vive.Core.Reference.Library.WordDeque
