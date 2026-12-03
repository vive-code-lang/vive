-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Laws.Chunks.Result

/-! Track each element across an arbitrary mix of front and back
    calls. Every position belongs to exactly one of the chunks
    already returned or to the remaining interval. -/
namespace Vive.Core.Reference.Library.Collection

namespace Chunks
theorem executes (d : Adapter.Implementation (next back e).spec p q) (h : valid r e) :
    (result r back e).runs p q d.cost.fixed := by
  have run := d.executes r
  rw [next_exact h] at run
  exact run

namespace Geometry
abbrev Interval := Iterator.Window
def remainingRange (t : Bounds) : Interval := ⟨t.first,t.stop⟩
def emit (t : Bounds) (back e : Bool) : Interval := ⟨offset t back e,offset t back e+width t back e⟩
def contains (p : Nat) (w : Interval) := if w.first ≤ p ∧ p < w.stop then 1 else 0
def occurrences (p : Nat) (xs : List Interval) := (xs.map (contains p)).sum
structure Walk where
  left : Bounds
  items : List Interval
def walk (t : Bounds) (e : Bool) : List Bool → Walk
  | [] => ⟨t,[]⟩
  | b::bs =>
    if t.count=0 then ⟨t,[]⟩ else
      let rest := walk (after t b e) e bs
      {rest with items:=emit t b e :: rest.items}

variable {t : Bounds}
theorem Valid.cut (h : Valid t n e) (live : t.count>0) (b : Bool) (p : Nat) :
    contains p (emit t b e)+contains p (remainingRange (after t b e))=contains p (remainingRange t) := by
  obtain ⟨first,last,touch⟩ := h.cover (back:=b) live
  split at touch <;> rcases touch with ⟨a,c,d⟩ <;>
    simp only [contains,remainingRange,emit] <;> split <;> split <;> split <;> omega

theorem Valid.walk (h : Valid t n e) (schedule : List Bool) :
    let z := Geometry.walk t e schedule
    Valid z.left n e ∧ z.left.count=t.count-schedule.length ∧ z.items.length=min t.count schedule.length := by
  induction schedule generalizing t with
  | nil => simp [Geometry.walk,h]
  | cons b bs ih =>
    by_cases empty : t.count=0
    · simp [Geometry.walk,empty,h]
    · have ok := h.advance (back:=b) (Nat.pos_of_ne_zero empty)
      obtain ⟨v,cnt,len⟩ := ih ok
      have one : (after t b e).count=t.count-1 := rfl
      simp [Geometry.walk,empty,v,cnt,len,one]
      omega

theorem Valid.accounts (h : Valid t n e) (schedule : List Bool) (p : Nat) :
    let z := Geometry.walk t e schedule
    occurrences p z.items+contains p (remainingRange z.left)=contains p (remainingRange t) := by
  induction schedule generalizing t with
  | nil => simp [Geometry.walk,occurrences]
  | cons b bs ih =>
    by_cases empty : t.count=0
    · simp [Geometry.walk,empty,occurrences]
    · have nz := Nat.pos_of_ne_zero empty
      have take := h.cut nz b p
      have rest := ih (h.advance (back:=b) nz)
      simp only [Geometry.walk,empty,↓reduceIte,occurrences,List.map_cons,List.sum_cons]
      unfold occurrences at rest; dsimp only at rest
      omega

theorem Valid.complete (h : Valid t n e) (schedule : List Bool) (more : t.count ≤ schedule.length) (p : Nat) :
    occurrences p (Geometry.walk t e schedule).items=contains p (remainingRange t) := by
  obtain ⟨v,cnt,_⟩ := h.walk schedule
  have zero := v.empty.mp (cnt.trans (Nat.sub_eq_zero_of_le more))
  have done_ : contains p (remainingRange (Geometry.walk t e schedule).left)=0 := by
    unfold contains remainingRange; dsimp only; split <;> omega
  have covered := h.accounts schedule p
  dsimp only at covered
  omega
end Geometry
end Chunks

end Vive.Core.Reference.Library.Collection
