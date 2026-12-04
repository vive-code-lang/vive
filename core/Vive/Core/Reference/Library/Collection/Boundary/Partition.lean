-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Walk

/-! Maximal groups are the intervals between consecutive cuts of
    the original slice. They have a unique order in the source. -/
namespace Vive.Core.Reference.Library.Collection

namespace Boundary

abbrev Endpoints := Nat × Nat
def Window.ends (w : Window) : Endpoints := (w.low,w.high)
def Slice.edge (s : Slice) (m : Mode) (f : Judge) (k : Nat) := k=0 ∨ k=s.data.size ∨ s.cut m f k
def Window.anchored (w : Window) (m : Mode) (f : Judge) :=
  w.source.edge m f w.low ∧ w.source.edge m f w.high
structure Segment (boundary : Nat → Prop) (i j : Nat) : Prop where
  low : boundary i
  high : boundary j
  nonempty : i<j
  internal : ∀ k, i<k → k<j → ¬boundary k
inductive Segments (boundary : Nat → Prop) : Nat → Nat → List Endpoints → Prop where
  | nil (i) : Segments boundary i i []
  | cons : Segment boundary i j → Segments boundary j h xs → Segments boundary i h ((i,j)::xs)

variable {bd : Nat → Prop}
theorem Segment.unique (a : Segment bd i j) (b : Segment bd i k) : j=k := by
  rcases Nat.lt_trichotomy j k with lt | eq | gt
  · exact False.elim (b.internal _ a.nonempty lt a.high)
  · exact eq
  · exact False.elim (a.internal _ b.nonempty gt b.high)
theorem Segments.ordered (a : Segments bd i h xs) : i≤h := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons s _ ih => exact Nat.le_trans (Nat.le_of_lt s.nonempty) ih
theorem Segments.unique (a : Segments bd i h xs) (b : Segments bd i h ys) : xs=ys := by
  induction a generalizing ys with
  | nil =>
    cases b with
    | nil => rfl
    | cons s e => have := s.nonempty; have := e.ordered; omega
  | cons s e ih =>
    cases b with
    | nil => have := s.nonempty; have := e.ordered; omega
    | cons t other =>
      cases s.unique t
      rw [ih other]
theorem Segments.append (a : Segments bd i j xs) (b : Segments bd j h ys) : Segments bd i h (xs++ys) := by
  induction a with
  | nil => exact b
  | cons seg _ ih => exact .cons seg (ih b)

variable {w : Window} {m : Mode} {f : Judge} {back : Bool}
theorem Slice.anchored (s : Slice) : s.all.anchored m f := ⟨.inl rfl,.inr (.inl rfl)⟩
private theorem splitAt (h : Nearest w m back f n) (v : w.valid) (ok : w.anchored m f) :
    w.source.edge m f (w.at_ back n) := by
  by_cases lt : n<w.length
  · exact .inr (.inr (h.hit lt))
  have eq := Nat.le_antisymm h.bound (Nat.le_of_not_gt lt)
  cases back
  · rw [show w.at_ false n=w.high by simp [Window.at_,eq,Window.length,v.1]]
    exact ok.2
  · rw [show w.at_ true n=w.low by have := v.1; simp [Window.at_,eq,Window.length]; omega]
    exact ok.1
theorem Nearest.tail_anchor (h : Nearest w m back f n) (v : w.valid) (ok : w.anchored m f) :
    (w.tail back n).anchored m f := by
  have hit := splitAt h v ok
  cases back
  · exact ⟨hit,ok.2⟩
  · exact ⟨ok.1,hit⟩
private theorem interior (h : Nearest w m back f n) (v : w.valid)
    (low : (w.piece back n).low<k) (high : k<(w.piece back n).high) :
    ¬w.source.edge m f k := by
  let d := if back then w.high-k else k-w.low
  have bound := h.bound
  have facts : 0<k ∧ k<w.source.data.size ∧ 0<d ∧ d<n ∧ w.at_ back d=k := by
    cases back <;> simp [Window.piece,Window.length,Window.valid,Window.at_,d] at * <;> omega
  obtain ⟨pos,limit,live,seen,at_⟩ := facts
  have no := h.before d live seen
  rw [Window.cuts,at_] at no
  simp [Slice.edge,no,Nat.ne_of_gt pos,Nat.ne_of_lt limit]
theorem Nearest.segment (h : Nearest w m back f n) (v : w.valid) (ok : w.anchored m f) :
    let part := w.piece back n
    Segment (w.source.edge m f) part.low part.high := by
  have positive := h.positive
  have bound := (Window.partition v h.bound back).1
  unfold Window.length at bound
  have hit := splitAt h v ok
  refine ⟨?_,?_,by omega,fun _ => interior h v⟩
  · cases back
    · exact ok.1
    · exact hit
  · cases back
    · exact hit
    · exact ok.2
end Boundary

end Vive.Core.Reference.Library.Collection
