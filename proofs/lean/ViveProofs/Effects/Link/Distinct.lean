-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! In a list with distinct keys, two entries that supply the same
    key are equal. An entry can supply one key or several. -/
namespace ViveProofs.Effects.Link

theorem distinct_owner {α β : Type} {x y : α} {k : β} (emit : α → List β) (xs : List α) (clean : (xs.flatMap emit).Nodup)
    (left : x ∈ xs) (right : y ∈ xs) (a : k ∈ emit x) (b : k ∈ emit y) : x = y := by
  induction xs with
  | nil => cases left
  | cons head tail ih =>
    obtain ⟨_,more,apart⟩ := List.pairwise_append.mp (show (emit head ++ tail.flatMap emit).Nodup from clean)
    rcases List.mem_cons.mp left with rfl | lx <;> rcases List.mem_cons.mp right with rfl | ry
    · rfl
    · exact (apart _ a _ (List.mem_flatMap.mpr ⟨_,ry,b⟩) rfl).elim
    · exact (apart _ b _ (List.mem_flatMap.mpr ⟨_,lx,a⟩) rfl).elim
    · exact ih more lx ry

theorem unique_key {α β : Type} {a b : α} (key : α → β) (xs : List α) (distinct : (xs.map key).Nodup)
    (left : a ∈ xs) (right : b ∈ xs) (eq : key a = key b) : a = b := by
  rw [List.map_eq_flatMap] at distinct
  exact distinct_owner _ xs distinct left right (k := key a) (by simp) (by simp [eq])

theorem unique_array_key {α β : Type} {a b : α} {key : α → β} {xs : Array α}
    (distinct : (xs.toList.map key).Nodup) (left : a ∈ xs) (right : b ∈ xs)
    (eq : key a = key b) : a = b :=
  unique_key key xs.toList distinct (Array.mem_toList.mpr left) (Array.mem_toList.mpr right) eq

end ViveProofs.Effects.Link
