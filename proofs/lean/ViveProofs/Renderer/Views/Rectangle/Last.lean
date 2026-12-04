-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Rectangle.Order

/-! Both schedules end at the upper corner. A caller-visible
    final sample, or intermediate scalar left in a live slot,
    consequently comes from the same point. -/
namespace ViveProofs.Renderer.Views.Rectangle
open Vive.C.Views.Rectangle

def Ends (xs : List α) (x : α) := ∃ rest, xs = rest++[x]

theorem Ends.map {xs : List α} (h : Ends xs x) (f : α → β) : Ends (xs.map f) (f x) := by
  obtain ⟨ys,rfl⟩ := h
  exact ⟨ys.map f,by simp⟩

theorem Ends.flat {xs : List α} {f : α → List β} (h : Ends xs x) (last : Ends (f x) y) : Ends (xs.flatMap f) y := by
  obtain ⟨ys,rfl⟩ := h
  obtain ⟨zs,eq⟩ := last
  exact ⟨ys.flatMap f ++ zs,by simp [eq]⟩

theorem Ends.band (rows : Ends rs r) (cols : Ends cs c) : Ends (cross rs cs) ⟨r,c⟩ :=
  rows.flat (cols.map _)

theorem endRange (start n : Nat) (h : n>0) : Ends (List.range' start n) (start+n-1) := by
  cases n
  · omega
  · rename_i k
    refine ⟨List.range' start k,?_⟩
    have eq := @List.range'_append_1 start k 1
    simpa only [List.range',Nat.add_succ,Nat.succ_sub_one] using eq.symm

private theorem blocks (start n step : Nat) (h : step>0) (pos : n>0) :
    ∃ xs, Ends (segments start n step) xs ∧ Ends xs (start+n-1) := by
  fun_induction segments start n step
  · omega
  · rename_i s n z next ih
    rw [segments,if_neg z]
    dsimp only
    by_cases e : n=next
    · have empty : segments (s+next) (n-next) step = [] := by rw [segments,if_pos (.inl (by omega))]
      rw [empty]
      exact ⟨_,⟨[],rfl⟩,by simpa [show min n step=n from e.symm] using endRange s n pos⟩
    · obtain ⟨xs,⟨tail,split_⟩,final_⟩ := ih (by omega)
      refine ⟨xs,⟨List.range' s next::tail,by rw [split_];rfl⟩,?_⟩
      simpa only [show s+next+(n-next)=s+n by omega] using final_

theorem corner (g : Grid) (a : g.rows>0) (b : g.cols>0) (h : o.positive) :
    Ends (g.schedule o) g.last := by
  cases o with
  | column =>
    have row := endRange 0 g.rows a
    have col := endRange 0 g.cols b
    simp only [Nat.zero_add] at row col
    exact col.flat (row.map _)
  | tiled r c =>
    have cap : r>0 ∧ c>0 := by simpa [Order.positive] using h
    obtain ⟨rs,tiles_,row⟩ := blocks 0 g.rows r cap.1 a
    obtain ⟨cs,strips,col⟩ := blocks 0 g.cols c cap.2 b
    simp only [Nat.zero_add] at row col
    exact tiles_.flat (strips.flat (row.band col))

end ViveProofs.Renderer.Views.Rectangle
