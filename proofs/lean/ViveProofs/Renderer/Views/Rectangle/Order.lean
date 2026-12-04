-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Rectangle.Order

/-! Interchange and tiling are permutations of the full rectangle.
    Clipped edge tiles count every residual point exactly once. -/
namespace ViveProofs.Renderer.Views.Rectangle
open Vive.C.Views.Rectangle

theorem segment_range (start n step : Nat) (pos : step>0) :
    (segments start n step).flatten = List.range' start n := by
  fun_induction segments start n step
  · rename_i s n z
    have : n=0 := by omega
    rw [this,segments];simp
  · rename_i s n z next ih
    rw [segments,if_neg z,List.flatten_cons,ih]
    rw [List.range'_append_1]
    congr 1; omega

private theorem group {xs : List α} {f g : α → List β} (per : ∀ x, (f x).Perm (g x)) :
    (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact (per x).append ih

private theorem collect (xs : List α) (f g : α → List β) :
    (xs.flatMap (fun x => f x ++ g x)).Perm (xs.flatMap f ++ xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have one := ih.append_left (f x ++ g x)
    have swap : (g x ++ xs.flatMap f).Perm (xs.flatMap f ++ g x) := List.perm_append_comm
    have next := (swap.append_right (xs.flatMap g)).append_left (f x)
    simp only [List.append_assoc] at one next
    simpa only [List.flatMap_cons,List.append_assoc] using one.trans next

theorem commute (xs : List α) (ys : List β) (f : α → β → List γ) :
    (xs.flatMap fun x => ys.flatMap (f x)).Perm (ys.flatMap fun y => xs.flatMap (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have part := ih.append_left (ys.flatMap (f x))
    exact part.trans (collect ys (f x) (fun y => xs.flatMap fun x => f x y)).symm

private theorem grouped (rs : List (List α)) (f : α → List β) :
    rs.flatMap (List.flatMap f) = rs.flatten.flatMap f := by
  induction rs <;> simp_all

private theorem mapped (rs : List (List α)) (f : α → β) :
    (rs.flatMap fun r => r.map f) = rs.flatten.map f := by
  induction rs <;> simp_all

private theorem singles (rs : List α) (f : α → β) :
    (rs.flatMap fun r => [f r]) = rs.map f := by
  induction rs <;> simp_all

private theorem tiles (rs cs : List (List Nat)) :
    (rs.flatMap fun rows => cs.flatMap (cross rows)).Perm (cross rs.flatten cs.flatten) := by
  have per (row : List Nat) := commute cs row (fun columns i => columns.map (Point.mk i))
  have same := group (xs:=rs) per
  unfold cross
  simpa only [grouped,mapped] using same

theorem permutation (g : Grid) (h : o.positive) : (g.schedule o).Perm g.initial := by
  cases o with
  | column =>
    have p := commute (List.range' 0 g.cols) (List.range' 0 g.rows) (fun c r => [Point.mk r c])
    simpa only [Grid.schedule,Grid.initial,cross,singles] using p
  | tiled x y =>
    have cap : x>0 ∧ y>0 := by simpa [Order.positive] using h
    simpa [Grid.schedule,Grid.initial,segment_range _ _ _ cap.1,segment_range _ _ _ cap.2] using
      tiles (segments 0 g.rows x) (segments 0 g.cols y)

theorem member {g : Grid} {x : Point} : x ∈ g.initial ↔ g.bounds x := by
  cases x
  simp [Grid.initial,cross,Grid.bounds,List.mem_range']

theorem native_stop (start goal step : UInt64) (live : start ≤ goal) :
    (if goal-start < step then goal else start+step).toNat = start.toNat + min (goal.toNat - start.toNat) step.toNat := by
  have bound := goal.toNat_lt
  have h := UInt64.le_iff_toNat_le.mp live
  simp only [UInt64.lt_iff_toNat_lt,UInt64.toNat_sub_of_le _ _ live]
  split <;> rename_i test_
  · omega
  · rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega

end ViveProofs.Renderer.Views.Rectangle
