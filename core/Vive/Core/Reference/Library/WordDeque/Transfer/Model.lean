-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Index

/-! Moving a suffix leaves a growing interval of vacancies in the
    donor. The receiver is always an ordinary ring. Their heads,
    capacities and wrap points are independent. -/
namespace Vive.Core.Reference.Library.WordDeque.Transfer
open Vive.Core.Reference Library.WordDeque

structure Run where
  src : Ring Value
  dst : Ring Value
  cut : Nat
  origin : src.Valid
  target : dst.Valid
  inside : cut≤src.len
  room : dst.len+(src.len-cut)≤dst.cap

namespace Run
variable (r : Run)
abbrev count := r.src.len-r.cut
def rest := {r.src with items := r.src.items.take r.cut}
def joined := {r.dst with items := r.dst.items ++ r.src.items.drop r.cut}
def donor (i : Nat) : Image Value := ⟨r.src.cap,r.src.len-i,fun j =>
  if r.cut ≤ r.src.offset j ∧ r.src.offset j < r.cut+i then none else r.src.image.cell j⟩
def dest (i : Nat) : Ring Value := {r.dst with items := r.dst.items ++ (r.src.items.drop r.cut).take i}
def item (i : Nat) := r.src.get (r.cut+i)

theorem source (h : i<r.count) : r.cut+i<r.src.len := by unfold count at h;omega
theorem space (h : i<r.count) : r.dst.len+i<r.dst.cap := by have := r.room;unfold count at h;omega
theorem length (h : i≤r.count) : (r.dest i).len=r.dst.len+i := by
  simp only [dest,Ring.len,List.length_append,List.length_take,List.length_drop]
  rw [Nat.min_eq_left (show i≤r.src.items.length-r.cut from h)]
theorem destination (h : i≤r.count) : (r.dest i).Valid := by
  refine ⟨r.target.fits,r.target.head,?_⟩
  rw [r.length h];exact Nat.le_trans (Nat.add_le_add_left h _) r.room
theorem remaining : r.rest.Valid := by
  refine ⟨r.origin.fits,r.origin.head,?_⟩
  have := r.origin.bound
  simp only [rest,Ring.len,List.length_take] at *;omega
@[simp] theorem empty : r.dest 0=r.dst := by simp [dest]
@[simp] theorem full : r.dest r.count=r.joined := by
  have len : (r.src.items.drop r.cut).length=r.count := by simp [count,Ring.len]
  simp only [dest,joined,←len,List.take_length]
theorem complete : r.joined.Valid := by rw [←r.full];exact r.destination (Nat.le_refl _)

private theorem cell (i) (h : j<r.src.cap) :
    (r.donor i).cell (r.src.pos j) = if r.cut≤j ∧ j<r.cut+i then none else r.src.items[j]? := by
  simp only [donor,r.origin.index h,r.origin.indexed h]
theorem first : (r.donor 0).storage=r.src.image.storage := by
  apply r.origin.same (s:=r.donor 0) (t:=r.src.image) rfl rfl rfl
  intro j h; rw [r.cell _ h,r.origin.indexed h,if_neg (by omega)]
theorem last : (r.donor r.count).storage=r.rest.image.storage := by
  have bound := r.inside
  refine r.origin.same rfl rfl ?_ (fun j h => ?_)
  · simp only [donor,count,rest,Ring.image,Ring.len,List.length_take] at *;omega
  · rw [r.cell _ h]
    change _=r.rest.image.cell (r.rest.pos j)
    rw [r.remaining.indexed h]
    simp only [rest,List.getElem?_take]
    by_cases keep : j<r.cut
    · rw [if_neg (by omega),if_pos keep]
    · rw [if_neg keep];split
      · rfl
      · rename_i outside
        exact getElem?_neg _ _ (by unfold count Ring.len at *;omega)

theorem live (h : i<r.count) : (r.donor i).cell (r.src.pos (r.cut+i))=some (r.item i) := by
  have low := r.source h
  rw [r.cell _ (Nat.lt_of_lt_of_le low r.origin.bound),if_neg (by omega)]
  exact Ring.get_eq low
theorem vacant (h : i<r.count) : (r.dest i).image.cell (r.dst.pos (r.dst.len+i))=none := by
  have low := Nat.le_of_lt h
  exact (r.destination low).vacant (Nat.le_of_eq (r.length low)) (r.space h)
theorem cleared (h : i<r.count) :
    ((r.donor i).take (r.src.pos (r.cut+i))).storage=(r.donor (i+1)).storage := by
  apply r.origin.same rfl rfl (by simp [Image.take,donor];omega)
  intro j lt
  rw [r.origin.taken (Nat.lt_of_lt_of_le (r.source h) r.origin.bound) lt,r.cell _ lt,r.cell _ lt]
  split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)
theorem filled (h : i<r.count) :
    ((r.dest i).image.put (r.dst.pos (r.dst.len+i)) (r.item i)).storage=(r.dest (i+1)).image.storage := by
  have lo := Nat.le_of_lt h
  refine r.target.same rfl rfl ?_ (fun j lt => ?_)
  · change (r.dest i).len+1=(r.dest (i+1)).len
    rw [r.length lo,r.length h];omega
  · rw [Image.put,r.target.written (r.space h) lt]
    have at_ (k) (ok : k≤r.count) : (r.dest k).image.cell (r.dst.pos j)=(r.dest k).items[j]? :=
      (r.destination ok).indexed lt
    rw [at_ _ lo,at_ _ h]
    simp only [dest,List.getElem?_append,List.getElem?_take,List.getElem?_drop]
    unfold Ring.len
    by_cases same : r.dst.items.length+i=j
    · subst j
      rw [if_pos rfl,if_neg (by omega),show r.dst.items.length+i-r.dst.items.length=i by omega,
        if_pos (by omega),Ring.get_eq (r.source h)]
      rfl
    · rw [if_neg same]
      split <;> first | rfl | (split <;> split <;> first | rfl | omega)
end Run
end Vive.Core.Reference.Library.WordDeque.Transfer
