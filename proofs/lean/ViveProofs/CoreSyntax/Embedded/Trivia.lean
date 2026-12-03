-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Embedded.Marker

/-! Between the matching Surface brace and the Core terminator
    only whitespace or comment spans may appear. -/
namespace ViveProofs.CoreSyntax.Embedded
open Text (Suffix width)
open Vive.Source.Rows (Row)
open Vive.Source.Braced (following)
open Vive.Surface (Site)
open Grammar.Lexer (select advance Longest)

inductive Trivia (text : String) : Nat → Site → List Char → List Char → Row → Prop where
  | here (hit : Marker text pos site (c::cs) row) : Trivia text pos site (c::cs) [] row
  | skip (no : Outside text pos site (c::cs))
      (best : Longest ((select true c cs).form true c) (c::cs) piece rest) (full : piece ≠ [])
      (hidden : (select true c cs).visible = false)
      (later : Trivia text (pos+width piece) (advance site piece) rest gap row) :
      Trivia text pos site (c::cs) (piece ++ gap) row

theorem Trivia.endpoint (h : Trivia text pos site chars gap row) :
    ∃ rest, chars = gap ++ rest ∧ Marker text (pos+width gap) (advance site gap) rest row := by
  induction h with
  | here hit => exact ⟨_,rfl,hit⟩
  | skip _ best _ _ later ih =>
    obtain ⟨_,last,marker_⟩ := ih
    exact ⟨_,by rw [best.split,last,List.append_assoc],by simpa [Nat.add_assoc] using marker_⟩

def continueAfter (text path : String) (site : Site) : Grammar.Lexer.Continue (Option Row) :=
  fun pos l c spelling => match spelling with
    | none => following text path pos l c
    | some t => Vive.Surface.failAt path site "S_SYNTAX" s!"expected 'end' after Surface body, found '{t}'"

theorem following_iff (h : Suffix text pos src) :
    following text path pos line col = .ok (some target) ↔ ∃ gap, Trivia text pos (.atPosition line col) src gap target := by
  let site := Site.atPosition line col
  cases src with
  | nil =>
    rw [following,dif_neg (Nat.not_lt.mpr (Nat.le_of_eq h.empty.symm))]
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad⟩; cases bad
  | cons c cs =>
    rw [following,dif_pos h.inside]
    cases raw : Vive.Source.Braced.marker text pos line col with
    | some r =>
      have marker_ := (marker_iff (site := site) h).mp raw
      constructor
      · intro same; cases same; exact ⟨_,.here marker_⟩
      · rintro ⟨_,proof⟩
        cases proof with
        | here mark =>
          have eq : some r = some target := raw.symm.trans ((marker_iff h).mpr mark)
          rw [← Option.some.inj eq]
        | skip no => exact (no _ marker_).elim
    | none =>
      let k := continueAfter text path site
      have skip := (outside_iff (site := site) h).mp raw
      change Vive.Surface.Lexer.scanStep text path true pos line col h.inside (fun i => k i.val) = _ ↔ _
      rcases Grammar.Lexer.scanStep_effect (path := path) (mode := true) (line := line) (col := col) h k with
        ⟨miss,fail⟩ | ⟨piece,rest,best,live,eq⟩
      · rw [fail]
        constructor
        · intro bad; cases bad
        · rintro ⟨_,proof⟩
          cases proof with
          | here hit => exact (skip _ hit).elim
          | skip _ choice => exact (choice.exists miss).elim
      · rw [eq,Grammar.Lexer.resumed]
        simp only [k,continueAfter,Grammar.Lexer.Category.emitted]
        cases hidden : (select true c cs).visible
        · simp only [Bool.false_eq_true,if_false]
          rw [following_iff (Suffix.advance (best.split ▸ h)),Grammar.Lexer.advance_origin]
          constructor
          · rintro ⟨_,tail⟩; exact ⟨_,.skip skip best live hidden tail⟩
          · rintro ⟨_,proof⟩
            cases proof with
            | here mark => exact (skip _ mark).elim
            | skip _ choice _ _ tail =>
              obtain ⟨rfl,rfl⟩ := best.unique choice
              exact ⟨_,tail⟩
        · constructor
          · intro bad; cases bad
          · rintro ⟨_,proof⟩
            cases proof with
            | here mark => exact (skip _ mark).elim
            | skip _ _ _ trivia => simp [hidden] at trivia
termination_by src.length
decreasing_by
  have split_ := congrArg List.length best.split
  have full : 0 < piece.length := List.length_pos_iff.mpr live
  simp only [List.length_append] at split_
  subst_vars
  omega

end ViveProofs.CoreSyntax.Embedded
