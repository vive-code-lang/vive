-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Layout.Template.Parts

/-! Joining an interpolated name consumes a maximal run of parts.
    Every constituent is located at its Unicode scalar offset in
    the original row, independent of replacement widths. -/
namespace ViveProofs.Parser.Layout.Template
open Vive.Surface
open Vive.Surface.Frame.Template

inductive Joined (ts : Array Token) : Nat → Nat → Prop
  | last (part : Part ts i j) (stop : ¬ Follows ts j) : Joined ts i j
  | more (part : Part ts i j) (cont : Follows ts j) (rest : Joined ts j k) : Joined ts i k

theorem Joined.bounds (x : Joined ts i j) : i < j ∧ j ≤ ts.size := by
  induction x with
  | last p => exact p.bounds
  | more p _ _ h => exact ⟨Nat.lt_trans p.bounds.1 h.1,h.2⟩

theorem Joined.exists_ (ts : Array Token) (live : i < ts.size) : ∃ j, Joined ts i j := by
  obtain ⟨j,p⟩ := Part.exists_ live
  have move := p.bounds.1
  by_cases continues : follows ts j
  · have keep := follows_iff.mp continues
    obtain ⟨k,tail⟩ := Joined.exists_ ts keep.live
    exact ⟨k,.more p keep tail⟩
  · exact ⟨j,.last p (mt follows_iff.mpr continues)⟩
termination_by ts.size-i

theorem Joined.read (h : Joined ts i j) (acc : String) : gather ts i acc = (j,acc ++ spelling ts i j) := by
  induction h generalizing acc with
  | last part stop =>
    have bounds := part.bounds
    rw [gather,if_pos (by omega),part.read]
    simp [mt follows_iff.mp stop]
  | more part cont tail ih =>
    have ⟨lo,fit⟩ := part.bounds
    rw [gather,if_pos (by omega),part.read]
    simp only [follows_iff.mpr cont,↓reduceIte]
    rw [ih,spelling_join (Nat.le_of_lt lo) (Nat.le_of_lt tail.bounds.1),String.append_assoc]

theorem gather_iff (live : i < ts.size) :
    gather ts i acc = (j,word) ↔ Joined ts i j ∧ word = acc ++ spelling ts i j := by
  constructor
  · obtain ⟨k,p⟩ := Joined.exists_ ts live
    rw [p.read]
    intro eq
    cases eq
    exact ⟨p,rfl⟩
  · rintro ⟨p,rfl⟩; exact p.read acc

theorem Joined.stop (h : Joined ts i j) : ¬ Follows ts j := by
  induction h with
  | last _ no => exact no
  | more _ _ _ ih => exact ih

theorem Joined.touch (h : Joined ts i j) (start : i ≤ k) (next : k+1 < j) : Touch ts k := by
  induction h with
  | last p => exact p.touch start next
  | @more i mid stop p keep _ ih =>
    by_cases inside : k+1 < mid
    · exact p.touch start inside
    by_cases edge : k+1 = mid
    · simpa [←edge] using keep.1
    · exact ih (by omega) next

theorem Joined.position (h : Joined ts i j) (lo : i ≤ k) (hi : k < j) :
    ts[k]!.line = ts[i]!.line ∧ ts[k]!.column = ts[i]!.column + extent ts i k := by
  induction k with
  | zero => have eq : i=0 := by omega
            simp [eq,extent]
  | succ k ih =>
    by_cases first : k+1=i
    · simp [first,extent]
    obtain ⟨line,col⟩ := ih (by omega) (by omega)
    have point := h.touch (by omega) hi
    have at_ := point.next
    refine ⟨point.line.trans line,?_⟩
    rw [point.column,Token.endColumn,col,extent_next (by omega) (by omega),Nat.add_assoc]

private theorem after_hole (joined : Joined ts i j) (lit : Hole ts i) : i+3 ≤ j := by
  cases joined with
  | last p => cases p <;> first | contradiction | omega
  | more p _ tail => have := tail.bounds.1; cases p <;> first | contradiction | omega

theorem Joined.hole (x : Joined ts i j) (first : Hole ts i ∨ Touch ts i ∧ Hole ts (i+1)) :
    ∃ k, i ≤ k ∧ k+3 ≤ j ∧ Hole ts k := by
  rcases first with hole | ⟨next,hole⟩
  · exact ⟨i,Nat.le_refl _,after_hole x hole,hole⟩
  cases x with
  | last p stop =>
    cases p with
    | one => exact (stop ⟨next,.inl (.inl hole)⟩).elim
    | hole h => exact ⟨i,by omega,by omega,h⟩
  | more p _ tail =>
    have beyond := tail.bounds.1
    cases p with
    | one => exact ⟨i+1,by omega,after_hole tail hole,hole⟩
    | hole h => exact ⟨i,by omega,by omega,h⟩

/-- A written hole occupies three tokens. A supplied name occupies one. -/
theorem Joined.selection (x : Joined ts i j) (first : Starts ts i) :
    (∃ k, i ≤ k ∧ k+3 ≤ j ∧ Hole ts k) ∨ (∃ k, i ≤ k ∧ k < j ∧ suppliedQuote ts[k]!) := by
  rcases first with (hole | quote) | ⟨next, (hole | quote), _⟩
  · exact .inl (x.hole (.inl hole))
  · exact .inr ⟨i,by omega,x.bounds.1,quote⟩
  · exact .inl (x.hole (.inr ⟨next,hole⟩))
  · have bound := x.bounds.1
    have later : j ≠ i+1 := by
      intro stop
      subst j
      exact x.stop ⟨next,.inl (.inr quote)⟩
    exact .inr ⟨i+1,by omega,by omega,quote⟩

end ViveProofs.Parser.Layout.Template
