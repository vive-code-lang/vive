-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.State

/-! A run keeps its first resident and records later equal residents
    in the order they are discarded. Distinct allocations can compare equal. -/
namespace Vive.Core.Reference.Library.VectorDedup.Natural

structure Result (α : Type) where
  kept : List α
  released : List α

def fold (same : α → α → Bool) (x : α) : List α → Result α
  | [] => ⟨[x],[]⟩
  | y::xs =>
    if same x y then
      let rest := fold same x xs
      {rest with released := y :: rest.released}
    else
      let rest := fold same y xs
      {rest with kept := x :: rest.kept}

def runs (same : α → α → Bool) : List α → Result α
  | [] => ⟨[],[]⟩
  | x::xs => fold same x xs

def settle (repr : α → Value) (m : Memory) (xs : List α) :=
  xs.foldl (fun acc x => Reference.release (repr x) acc) m

private theorem partitioned (x : α) (xs : List α) (same) :
    ((fold same x xs).kept ++ (fold same x xs).released).Perm (x::xs) := by
  induction xs generalizing x with
  | nil => exact .refl _
  | cons y ys ih =>
    by_cases equal : same x y
    · simp only [fold,equal,↓reduceIte]
      exact (List.perm_middle.trans ((ih x).cons y)).trans (.swap x y ys)
    · simp only [fold,equal,↓reduceIte]
      exact (ih y).cons x

theorem accounted (same : α → α → Bool) (xs : List α) :
    ((runs same xs).kept ++ (runs same xs).released).Perm xs := by
  cases xs with
  | nil => exact .refl _
  | cons x xs => exact partitioned x xs same

private theorem equalRuns [BEq β] {same : α → α → Bool} (key : α → β) (agree : ∀ x y, (key x == key y) = same x y)
    (x : α) (xs : List α) (acc : List β) :
    List.eraseReps.loop (key x) (xs.map key) acc =
      acc.reverse ++ (fold same x xs).kept.map key := by
  induction xs generalizing x acc with
  | nil => simp [List.eraseReps.loop,fold]
  | cons y ys ih =>
    by_cases e : same x y <;> simp [List.eraseReps.loop,agree,e,ih,fold]

theorem contents [BEq β] {same : α → α → Bool} (key : α → β) (agree : ∀ x y, (key x == key y) = same x y)
    (xs : List α) : (runs same xs).kept.map key = (xs.map key).eraseReps := by
  cases xs with
  | nil => rfl
  | cons x xs => exact (equalRuns key agree x xs []).symm

end Vive.Core.Reference.Library.VectorDedup.Natural
