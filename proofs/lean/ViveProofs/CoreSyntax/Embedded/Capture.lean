-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Embedded.Braces
import ViveProofs.CoreSyntax.Embedded.Trivia
import ViveProofs.CoreSyntax.File.Location

/-! A captured block consists of its opening brace and LF followed
    by the exact source characters through the matching brace. The
    returned Core end row follows any intervening lexical trivia. -/
namespace ViveProofs.CoreSyntax.Embedded
open Text (Suffix width)
open Vive.Source.Rows (Row)
open Vive.Source.Braced (ending close following)
open Vive.Surface (Site)
open Grammar.Lexer (advance)

def firstSite (r : Row) := Site.atPosition (r.number+1) 1

def Capture (first : Row) (src : List Char) (mixed : Bool) (last : Row) (code : String) :=
  ∃ body tail gap, Braces mixed 1 src body tail ∧
    Trivia first.slice.str (first.after.byte + width body) (advance (firstSite first) body) tail gap last ∧
    code = "{\n" ++ String.mk body

private theorem stops : ending first path mode = .ok (some (last,code)) ↔
    ∃ end_, close first.slice.str path mode first.after.byte (first.number+1) 1 1 = .ok (some end_) ∧
      following first.slice.str path end_.byte end_.site.line end_.site.column = .ok (some last) ∧
      code = "{\n" ++ first.slice.str.extract ⟨first.after.byte⟩ ⟨end_.byte⟩ := by
  unfold ending
  dsimp only
  cases c : close first.slice.str path mode first.after.byte (first.number+1) 1 1 with
  | error => simp [bind,Except.bind]
  | ok o =>
    cases o with
    | none => simp [bind,Except.bind,pure,Except.pure]
    | some point =>
      simp only [bind,Except.bind]
      cases n : following first.slice.str path point.byte point.site.line point.site.column with
      | error => simp [n]
      | ok r => cases r <;> simp [n,pure,Except.pure,eq_comm]

theorem ending_iff (at_ : Suffix first.slice.str first.after.byte src) :
    ending first path mode = .ok (some (last,code)) ↔ Capture first src mode last code := by
  rw [stops]
  constructor
  · rintro ⟨_,hit,marker,spelled⟩
    obtain ⟨body,tail,braces,rfl⟩ := (close_iff at_).mp hit
    rw [braces.split] at at_
    obtain ⟨gap,after⟩ := (following_iff at_.advance).mp marker
    rw [endpoint,Grammar.Lexer.advance_origin] at after
    exact ⟨body,tail,gap,braces,after,by simpa [endpoint,at_.extract] using spelled⟩
  · rintro ⟨body,tail,gap,shape,after,spelled⟩
    refine ⟨_,(close_iff at_).mpr ⟨_,_,shape,rfl⟩,?_,?_⟩
    · rw [shape.split] at at_
      apply (following_iff at_.advance).mpr
      simpa [endpoint,firstSite,Grammar.Lexer.advance_origin] using (show ∃ gap, Trivia _ _ _ _ gap last from ⟨gap,after⟩)
    · rw [shape.split] at at_
      rw [endpoint,at_.extract]; exact spelled

theorem following_source (loc : File.Authored text first) (found : ending first path mode = .ok (some (last,code))) :
    ∃ src, Suffix text first.after.byte src := by
  obtain ⟨_,hit,_,_⟩ := stops.mp found
  have lt : first.after.byte < first.slice.str.utf8ByteSize := by
    by_cases inside : first.after.byte < first.slice.str.utf8ByteSize
    · exact inside
    · rw [close,if_neg (by decide),dif_neg inside] at hit
      cases hit
  rw [loc.source] at lt
  exact loc.after (Nat.lt_trans (Nat.lt_succ_self _) lt)

theorem ending_at_iff (loc : File.Authored text first) :
    ending first path mode = .ok (some (last,code)) ↔ ∃ src, Suffix text first.after.byte src ∧ Capture first src mode last code := by
  constructor
  · intro h
    obtain ⟨src,start⟩ := following_source loc h
    exact ⟨src,start,(ending_iff (by rwa [loc.source])).mp h⟩
  · rintro ⟨_,start,e⟩
    exact (ending_iff (by rwa [loc.source])).mpr e

private theorem Marker.tokens (h : Marker text pos site src last) (s : Suffix text pos src) :
    Vive.Source.lineTokens last.slice = ["end"] := by
  obtain ⟨_,_,_,line,body,rfl⟩ := h
  rw [line.split] at s
  exact (Unicode.lineTokens_iff s).mpr body

theorem Capture.interval (found : Capture first src mode last text) (begin_ : Suffix first.slice.str first.after.byte src) :
    ∃ body gap rest, src = body ++ gap ++ rest ∧ text = "{\n" ++ String.mk body ∧ (∃ inside, body = inside ++ ['}']) ∧
      last.slice.str = first.slice.str ∧ last.slice.startPos.byteIdx = first.after.byte + width (body ++ gap) ∧
      last.number = first.number + 1 + (body ++ gap).count '\n' ∧ Vive.Source.lineTokens last.slice = ["end"] := by
  obtain ⟨body,tail,gap,braces,follow,spelled⟩ := found
  obtain ⟨rest,remaining,mark⟩ := follow.endpoint
  have eq : src = body ++ gap ++ rest := by rw [braces.split,remaining,List.append_assoc]
  rw [eq] at begin_
  simp only [Nat.add_assoc,←Text.width_append,←Grammar.Lexer.advance_append] at mark
  have lex := mark.tokens begin_.advance
  obtain ⟨_,part,_,_,_,rfl⟩ := mark
  exact ⟨body,gap,rest,eq,spelled,braces.last (by decide),rfl,rfl,Grammar.Lexer.advance_line (firstSite _) _,lex⟩

end ViveProofs.CoreSyntax.Embedded
