-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Hole.Span
import Vive.Core.Reference.Library.WordDeque.Hole.Travel

/-! The vacancy travels less than a full turn. A crossing splits its path
    into two straight spans and one adjacent transfer between endpoints. -/
namespace Vive.Core.Reference.Library.WordDeque.Hole
variable {α : Type} [Resident α]

namespace Trip
variable (x : Trip α)
def point (d : Nat) := if x.forward then x.first+d else x.first-d
def spot (d : Nat) := x.v.pos (x.point d)
def image (d : Nat) := x.v.hole (x.point d)
def room := if x.forward then x.v.cap-1-x.offset else x.offset

@[simp] theorem origin : x.point 0 = x.first := by simp [point]
@[simp] theorem target : x.point x.count = x.stop := by
  have ord := x.ordered
  unfold point count
  split <;> simp_all <;> omega

theorem extent (b : d ≤ x.count) : x.point d ≤ x.v.len := by
  have l : x.first ≤ x.v.len := x.src
  have r : x.stop ≤ x.v.len := x.dst
  unfold point count at *
  split <;> simp_all <;> omega

theorem count_lt : x.count < x.v.cap := by
  have lo : x.first < x.v.cap := Nat.lt_of_le_of_lt x.src x.spare
  have hi : x.stop < x.v.cap := Nat.lt_of_le_of_lt x.dst x.spare
  unfold count; split <;> omega

theorem inside (b : d ≤ x.count) : x.point d < x.v.cap := Nat.lt_of_le_of_lt (x.extent b) x.spare
theorem validSpot (b : d ≤ x.count) : x.spot d < x.v.cap := x.r.valid.position (x.inside b)
theorem distance (fits : a+n ≤ x.count) :
    if x.forward then x.point a+n = x.point (a+n) else x.point (a+n)+n = x.point a := by
  unfold point count at *
  split <;> simp_all <;> omega

theorem progression (b : d ≤ x.count) :
    x.spot d = if d ≤ x.room then
        (if x.forward then x.offset+d else x.offset-d)
      else
        (if x.forward then d-(x.room+1) else x.v.cap-1-(d-(x.room+1))) := by
  have p := x.inside b
  have init : x.first < x.v.cap := Nat.lt_of_le_of_lt x.src x.spare
  have head : x.v.head < x.v.cap := x.r.valid.inside (by have := x.spare; omega)
  unfold count at b
  unfold point at p
  unfold spot point room offset Ring.pos Cycle.after
  cases h : x.forward <;> simp only [h,Bool.false_eq_true,↓reduceIte] at b p ⊢ <;>
    split <;> split <;> split <;> omega

def line (a n : Nat) : Prop :=
  if x.forward then x.spot a+n = x.spot (a+n) else x.spot (a+n)+n = x.spot a

theorem initialLine (b : n ≤ x.count) (room : n ≤ x.room) : x.line 0 n := by
  unfold line
  rw [Nat.zero_add,x.progression b,if_pos room]
  have initial : x.spot 0 = x.offset := by simp [spot,offset]
  rw [initial]
  unfold Trip.room at room
  split <;> simp_all <;> omega

theorem restLine (cross : x.room < x.count) :
    x.line (x.room+1) (x.count-(x.room+1)) := by
  unfold line
  have len := x.count_lt
  rw [Nat.add_sub_of_le (by omega),x.progression (d:=x.count) (by omega),if_neg (Nat.not_le.mpr cross),
    x.progression (d:=x.room+1) (by omega),if_neg (show ¬x.room+1 ≤ x.room by omega)]
  split <;> omega

theorem crossing (cross : x.room < x.count) :
    x.spot (x.room+1) = x.v.cap-1-x.spot x.room := by
  rw [x.progression (d:=x.room+1) (by omega),if_neg (show ¬x.room+1 ≤ x.room by omega),
    x.progression (d:=x.room) (by omega),if_pos (Nat.le_refl x.room)]
  have idx := x.offset_lt
  unfold room
  split <;> omega

theorem neighborAt (fits : a < x.count) : adjacent (x.point a) (x.point (a+1)) := by
  have unit := x.distance (a:=a) (n:=1) fits
  unfold adjacent
  split at unit <;> omega

def source (a n : Nat) := if x.forward then x.spot a+1 else x.spot (a+n)
def dest (a n : Nat) := if x.forward then x.spot a else x.spot (a+n)+1

theorem slide (fits : a+n ≤ x.count) (flat : x.line a n) :
    (x.image a).Movable (x.source a n) (x.dest a n) n ∧
    ((x.image a).transfer (x.source a n) (x.dest a n) n).storage = (x.image (a+n)).storage := by
  let low := if x.forward then x.point a else x.point (a+n)
  have within : low+n ≤ x.v.len := by
    have l := x.extent (d:=a) (by omega)
    have r := x.extent fits
    have dist := x.distance fits
    unfold low; split <;> simp_all <;> omega
  have straight : x.v.pos low+n < x.v.cap := by
    have l := x.validSpot (d:=a) (by omega)
    have r := x.validSpot fits
    unfold line spot at flat; unfold spot at l r; unfold low
    split <;> simp_all <;> omega
  let s : Span x.v := ⟨x.r.valid,low,n,x.spare,within,straight⟩
  have first : s.first x.forward = x.point a := by
    have d := x.distance fits
    cases f : x.forward <;> simp_all [s,Span.first,low]
  have last : s.first (!x.forward) = x.point (a+n) := by
    have d := x.distance fits
    cases f : x.forward <;> simp_all [s,Span.first,low]
  have src : s.source x.forward = x.source a n := by
    cases f : x.forward <;> simp [Span.source,s,source,low,spot,f]
  have dst : s.source (!x.forward) = x.dest a n := by
    cases f : x.forward <;> simp [Span.source,s,dest,low,spot,f]
  have ok := s.movable x.forward
  have done := s.move x.forward
  simp only [Span.hole,first,last,src,dst] at ok done
  exact ⟨ok,done⟩

end Trip
end Vive.Core.Reference.Library.WordDeque.Hole
