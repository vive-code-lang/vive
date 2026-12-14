-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Body.Boundary

/-! A comment at the left margin is internal to a template when its
    next content row is indented. A trailing comment stays outside.
    Only a row outside parentheses can end the body. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame.FamilyBody (next next_ge limit margin note content Layout boundary)

namespace Body

def Attached (lines : Array String) (i : Nat) :=
  ∃ j, Until lines content (i+1) j ∧ ∃ h : j < lines.size, lines[j].front.isWhitespace

def Boundary (lines : Array String) (i : Nat) (row : String) := margin row ∧ (note row → ¬Attached lines i)

def state (lines : Array String) (first : Nat) (asm : Bool) : Nat → Layout
  | 0 => .start asm
  | i+1 => if i < first then .start asm else (state lines first asm i).advance lines[i]!

theorem state_first : state lines first asm first = .start asm := by
  cases first <;> simp [state]

private theorem state_next (lo : first ≤ i) (live : i < lines.size) :
    state lines first asm (i+1) = (state lines first asm i).advance lines[i] := by
  rw [state,if_neg (by omega),getElem!_pos lines i live]

theorem state_trivia (lo : first ≤ i) (ordered : i ≤ j)
    (blank : ∀ k, i ≤ k → k < j → ∃ h : k < lines.size, ¬content lines[k]) :
    state lines first asm j = state lines first asm i := by
  induction ordered with
  | refl => rfl
  | @step j lt ih =>
    obtain ⟨h,miss⟩ := blank j lt (by omega)
    rw [state_next (Nat.le_trans lo lt) h,Layout.advance]
    simp [miss]
    exact ih fun k a b => blank k a (by omega)

abbrev Delimiter (lines : Array String) (first : Nat) (asm : Bool) (i : Nat) (row : String) :=
  (state lines first asm i).depth = 0 ∧ Boundary lines i row

abbrev Extent (lines : Array String) (first stop : Nat) (asm := false) :=
  Interval lines (Delimiter lines first asm) first stop

private theorem resumes (u : Until lines content (i+1) j) :
    lines[j]?.any (·.front.isWhitespace) ↔ Attached lines i := by
  constructor
  · intro h
    by_cases live : j < lines.size
    · exact ⟨j,u,live,by simpa [live] using h⟩
    · rw [getElem?_neg lines j live] at h; cases h
  · rintro ⟨k,g,live,space⟩
    have := u.unique g
    subst k
    simpa [live] using space

private theorem attached (hr : i < lines.size) (comment : note lines[i])
    (u : Until lines content (i+1) j) (resume : lines[j]?.any (·.front.isWhitespace))
    (rest : Interval lines (Delimiter lines first asm) j stop) :
    Interval lines (Delimiter lines first asm) i stop := by
  obtain ⟨k,v,live,space⟩ := (resumes u).mp resume
  have := u.unique v
  subst k
  have := u.order
  have := rest.order
  refine ⟨by omega,?_,rest.ending⟩
  intro a lo hi
  by_cases tail : j ≤ a
  · exact rest.before a tail hi
  have inside : a < lines.size := by omega
  refine ⟨inside,?_⟩
  intro ⟨_,left,detached⟩
  have isNote : note lines[a] := by
    by_cases eq : a = i
    · subst a; exact comment
    obtain ⟨_,trivia⟩ := u.before a (by omega) (by omega)
    simp [margin] at left
    simpa [content,left.2] using trivia
  exact detached isNote ⟨j,u.start (by omega) (by omega),live,space⟩

private theorem capture (lines : Array String) (asm : Bool) (lo : first ≤ i) :
    let hit := boundary lines i (state lines first asm i)
    Interval lines (Delimiter lines first asm) i hit.1 ∧ hit.2 = (state lines first asm hit.1).depth := by
  rw [boundary]
  split
  next live =>
    simp only [Bool.and_eq_true,beq_iff_eq]
    split
    next hit =>
      split
      next isNote =>
        let j := next lines content (i+1)
        have u : Until lines content (i+1) j := until_next ..
        have ord := u.order
        split
        next continues =>
          have shift : state lines first asm j = state lines first asm i := by
            apply state_trivia lo (by omega)
            intro a early later
            by_cases eq : a = i
            · subst a; exact ⟨live,by simp [content,isNote]⟩
            exact u.before a (by omega) later
          have tail := capture lines asm (show first ≤ j by omega)
          rw [shift] at tail
          exact ⟨attached live isNote u continues tail.1,tail.2⟩
        next detached =>
          exact ⟨⟨by omega,by intros; omega,fun _ => ⟨hit.1,hit.2,fun _ => mt (resumes u).mpr detached⟩⟩,hit.1.symm⟩
      next ordinary =>
        exact ⟨⟨by omega,by intros; omega,fun _ => ⟨hit.1,hit.2,fun h => (ordinary h).elim⟩⟩,hit.1.symm⟩
    next miss =>
      rw [←state_next lo live]
      obtain ⟨tail,final⟩ := capture lines asm (show first ≤ i+1 by omega)
      refine ⟨⟨Nat.le_trans (by omega) tail.order,?_,tail.ending⟩,final⟩
      intro j lower upper
      by_cases eq : j = i
      · subst j; exact ⟨live,fun h => miss ⟨h.1,h.2.1⟩⟩
      · exact tail.before j (by omega) upper
  next past => exact ⟨⟨by omega,by intros; omega,by intros; omega⟩,rfl⟩
termination_by lines.size - i
decreasing_by
  all_goals have := next_ge lines content (i+1); omega

theorem boundary_spec (lines : Array String) (first : Nat) (asm : Bool) :
    let hit := boundary lines first (.start asm)
    Extent lines first hit.1 asm ∧ hit.2 = (state lines first asm hit.1).depth := by
  have h := capture lines asm (Nat.le_refl first)
  rw [state_first] at h
  exact h

theorem limit_extent (lines : Array String) (first : Nat) (asm := false) :
    Extent lines first (limit lines first asm) asm :=
  (boundary_spec lines first asm).1

theorem limit_iff : limit lines first asm = stop ↔ Extent lines first stop asm :=
  ⟨fun eq => eq ▸ limit_extent lines first asm, (limit_extent lines first asm).unique⟩

open Vive.Surface.Frame.FamilyBody (locate firstStart?)

def RowAt (lines : Array String) (p : String → Bool) (asm : Bool) (i : Nat) (row : String) :=
  (state lines 0 asm i).depth = 0 ∧ p row

private theorem reaches (lines : Array String) (p : String → Bool) (asm : Bool) (i : Nat) :
    Interval lines (RowAt lines p asm) i (locate lines p i (state lines 0 asm i)) := by
  rw [locate]
  split
  next live =>
    simp only [Bool.and_eq_true,beq_iff_eq]
    split
    next hit => exact ⟨Nat.le_refl _,by intros; omega,fun _ => hit⟩
    next miss =>
      rw [←state_next (Nat.zero_le i) live]
      have rest := reaches lines p asm (i+1)
      refine ⟨Nat.le_trans (by omega) rest.order,?_,rest.ending⟩
      intro j lower upper
      by_cases eq : j = i
      · subst j; exact ⟨live,miss⟩
      · exact rest.before j (by omega) upper
  next past => exact ⟨Nat.le_refl _,by intros; omega,by intros; omega⟩
termination_by lines.size-i

private theorem located (lines : Array String) (p : String → Bool) (asm : Bool) :
    Interval lines (RowAt lines p asm) 0 (locate lines p 0 (.start asm)) :=
  reaches lines p asm 0

private theorem first_eq : firstStart? lines p asm = if locate lines p 0 (.start asm) < lines.size then some (locate lines p 0 (.start asm)) else none := by
  unfold firstStart?
  split
  · rfl
  next miss =>
    split
    next live =>
      have h := ((located lines p asm).ending live).2
      exact (miss (Array.any_eq_true.mpr ⟨_,live,h⟩)).elim
    · rfl

theorem first_none : firstStart? lines p asm = none ↔ ∀ i (live : i < lines.size), ¬RowAt lines p asm i lines[i] := by
  have u := located lines p asm
  rw [first_eq]
  split
  next live => simp only [reduceCtorEq,false_iff]; exact fun bad => bad _ live (u.ending live)
  next past =>
    constructor
    · intro _ i live; exact (u.before i (Nat.zero_le _) (by omega)).choose_spec
    · intro _; rfl

theorem first_hit : firstStart? lines p asm = some i ↔ i < lines.size ∧ Interval lines (RowAt lines p asm) 0 i := by
  have u := located lines p asm
  rw [first_eq]
  constructor
  · split
    next live => intro eq; cases eq; exact ⟨live,u⟩
    next past => intro eq; cases eq
  · rintro ⟨live,v⟩; rw [u.unique v,if_pos live]

end Body
end ViveProofs.Parser.Family
