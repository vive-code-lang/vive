-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Coordinates

/-! Each of the three offsets increases strictly across a scalar.
    Binary search selects the same prefix in each coordinate system. -/
namespace ViveProofs.Text.Coordinates

open Vive.Source.Encoding
open Grammar.Lexer (Ascii)

inductive Measure : (Offset → Nat) → Prop
  | scalar : Measure Offset.scalar
  | byte : Measure Offset.byte
  | utf16 : Measure Offset.utf16

private theorem Measure.shift (h : Measure f) (p : Offset) (n : Nat) :
    f (p.shift n) = f p + n := by cases h <;> rfl

private theorem Measure.next (h : Measure f) (p : Offset) (c : Char) :
    f p < f (Wide.mk p c).after := by
  have := c.utf8Size_pos
  have pos : 0 < units c := by unfold units; split <;> decide
  cases h <;> simp [Wide.after, *]

private theorem Measure.monotone (h : Measure f) (p : Offset) (cs : List Char) :
    f p ≤ f (advance p cs) := by cases h <;> exact Nat.le_add_right ..

private theorem marks_append (p : Offset) (xs ys : List Char) :
    marks p (xs ++ ys) = marks p xs ++ marks (advance p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons c xs ih =>
    simp only [List.cons_append,marks,advance_cons,ih]
    split <;> rfl

private theorem Measure.bounds (h : Measure f) (member : w ∈ marks p xs) :
    f p ≤ f w.start ∧ f w.start < f (advance p xs) := by
  induction xs generalizing p with
  | nil => contradiction
  | cons c xs ih =>
    have next := h.next p c
    rw [advance_cons]
    rw [marks] at member
    split at member
    · obtain ⟨lower,upper⟩ := ih member
      exact ⟨Nat.le_trans (Nat.le_of_lt next) lower,upper⟩
    · rcases List.mem_cons.mp member with rfl | m
      · exact ⟨Nat.le_refl _,Nat.lt_of_lt_of_le next (h.monotone _ xs)⟩
      · obtain ⟨lower,upper⟩ := ih m
        exact ⟨Nat.le_trans (Nat.le_of_lt next) lower,upper⟩

private def last (ws : List Wide) : Offset := (ws.getLast?.map Wide.after).getD default

private theorem count_snoc (xs : List Char) (c : Char) :
    count (xs ++ [c]) = (Wide.mk (count xs) c).after := by
  simp [count,Wide.after]

private theorem shifted (p : Offset) (i j : Nat) : (p.shift i).shift j = p.shift (i+j) := by
  simp [Offset.shift,Nat.add_assoc]

/-- Only one-byte characters can follow the last recorded scalar. -/
private theorem gap (xs : List Char) :
    ∃ k, (last (marks default xs)).shift k = count xs := by
  rw [←List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact ⟨0,rfl⟩
  | cons c ys ih =>
    rw [List.reverse_cons]
    rw [marks_append,advance_zero,count_snoc,marks]
    split
    · rename_i ascii
      obtain ⟨k,eq⟩ := ih
      refine ⟨k+1,?_⟩
      simp only [marks,List.append_nil,←shifted,eq,ascii_after _ ascii]
    · exact ⟨0,by simp [marks,last,Offset.shift]⟩

theorem partition {f : α → Bool} {xs : Array α} (split : xs.toList = front ++ tail)
    (before : ∀ w ∈ front, f w) (after : ∀ w ∈ tail, ¬f w) :
    Vive.Analysis.partitionPoint xs f = front.length := by
  apply Vive.Analysis.partitionPoint_eq (by simp [Array.size_eq_length_toList,split])
  intro i hi
  have at_ := Array.getElem?_eq_getElem hi
  rw [←Array.getElem?_toList,split,List.getElem?_append] at at_
  split at at_
  · exact iff_of_true (before _ (List.mem_of_getElem? at_)) ‹_›
  · exact iff_of_false (after _ (List.mem_of_getElem? at_)) ‹_›

theorem plain {wide : Array Wide} (empty : wide.isEmpty) :
    locate wide f n = ⟨n,n,n⟩ := by
  have cut : Vive.Analysis.partitionPoint wide (fun w => f w.start < n) = 0 :=
    partition (front := []) (tail := []) (by simp [Array.isEmpty_iff.mp empty]) (by simp) (by simp)
  simp [locate,cut]

private theorem split_at (m : Measure f) {wide : Array Wide} (split : wide.toList = front ++ tail)
    (lower : ∀ w ∈ front, f w.start < n) (upper : ∀ w ∈ tail, n ≤ f w.start) :
    locate wide f n = (last front).shift (n - f (last front)) := by
  have size : wide.size = front.length + tail.length := by
    rw [Array.size_eq_length_toList,split,List.length_append]
  have cut : Vive.Analysis.partitionPoint wide (fun w => f w.start < n) = front.length :=
    partition split (by simpa using lower) (by simpa using upper)
  simp only [locate,cut,beq_iff_eq]
  split
  · rename_i empty
    have : front = [] := List.eq_nil_of_length_eq_zero empty
    subst front
    cases m <;> simp [last,Offset.shift,show (default : Offset) = ⟨0,0,0⟩ from rfl]
  · rename_i nonempty
    have hi : front.length - 1 < wide.size := by omega
    have end_ : front.getLast? = some wide[front.length-1] := by
      rw [List.getLast?_eq_getElem?,←List.getElem?_append_left (l₂ := tail) (by omega),
          ←split,Array.getElem?_toList,Array.getElem?_eq_getElem hi]
    rw [last,end_,getElem!_pos wide (front.length-1) hi]
    rfl

/-- Every scalar boundary is exact. An offset beyond EOF can have
    extra units, which contribute equally in each coordinate. -/
theorem outer (m : Measure f) {wide : Array Wide} (table : wide.toList = marks default (xs ++ ys))
    (past : pad = 0 ∨ ys = []) :
    locate wide f (f (count xs) + pad) = (count xs).shift pad := by
  rw [marks_append,advance_zero] at table
  rw [split_at m table]
  · obtain ⟨k,eq⟩ := gap xs
    rw [←eq,m.shift,shifted]
    congr 1
    omega
  · intro w hw
    have := (m.bounds hw).2
    rw [advance_zero] at this
    omega
  · intro w hw
    rcases past with rfl | rfl
    · exact (m.bounds hw).1
    · contradiction

theorem boundary (m : Measure f) {wide : Array Wide} (table : wide.toList = marks default (xs ++ ys)) :
    locate wide f (f (count xs)) = count xs := outer m table (.inl rfl)

/-- An interior UTF-16 unit selects the end of the surrogate pair. -/
theorem interior {wide : Array Wide} (table : wide.toList = marks default (xs ++ c::ys))
    (pos : 0 < n) (inside : n < units c) :
    locate wide Offset.utf16 (width16 xs + n) = count (xs ++ [c]) := by
  have wideC : ¬Ascii c := by intro h; rw [thin c h] at inside; omega
  let w := Wide.mk (count xs) c
  have split : wide.toList = (marks default xs ++ [w]) ++ marks w.after ys := by
    rw [table,marks_append,advance_zero,marks,if_neg wideC,List.append_assoc]
    rfl
  rw [split_at Measure.utf16 split]
  · have last_ : last (marks default xs ++ [w]) = w.after := by simp [last]
    rw [last_,count_snoc]
    have zero : width16 xs + n - w.after.utf16 = 0 := by simp [w,Wide.after,count]; omega
    rw [zero];rfl
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · have lt := (Measure.utf16.bounds h).2
      rw [advance_zero] at lt
      change v.start.utf16 < width16 xs at lt
      omega
    · have : v = w := List.mem_singleton.mp h
      subst v
      exact Nat.lt_add_of_pos_right pos
  · intro v hv
    have lo := (Measure.utf16.bounds hv).1
    change width16 xs + units c ≤ v.start.utf16 at lo
    omega

end ViveProofs.Text.Coordinates
