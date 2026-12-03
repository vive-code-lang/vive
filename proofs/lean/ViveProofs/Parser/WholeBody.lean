-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.StatementSyntax
import ViveProofs.Grammar.Lexer.Locations

/-! Complete standalone body syntax over the characters of the input.
    The scanner emits a unique final marker. The closing brace places
    the cursor in the buffer, so requiring that marker accounts for
    every token before it. -/
namespace ViveProofs.Parser
open Vive.Surface
open Grammar.Lexer

structure Terminal (tokens : Array Token) : Prop where
  last : tokens.back?.map (·.text) = some "<eof>"
  unique : ∀ {t} {i : Nat}, tokens[i]? = some t → (t.text = "<eof>" ↔ i + 1 = tokens.size)

theorem lex_terminal (h : lex path source line = .ok ts) : Terminal ts := ⟨lex_back h,lex_eof_iff h⟩

theorem mixed_terminal (h : lexMixed path source line = .ok ts) : Terminal ts :=
  ⟨lexMixed_back h,lexMixed_eof_iff h⟩

theorem Terminal.back (h : Terminal ts) : ts.back!.text = "<eof>" := by
  have last := h.last
  unfold Array.back? at last
  by_cases at_ : ts.size - 1 < ts.size
  · simpa [Array.back!, getElem!_pos ts (ts.size - 1) at_, at_] using last
  · simp [Array.getElem?_eq_none (Nat.le_of_not_gt at_)] at last

/-- The cursor's fallback beyond the array is the final marker as well. -/
theorem Terminal.marker (h : Terminal s.tokens) :
    (token s).text = "<eof>" ↔ s.tokens.size ≤ s.pos + 1 := by
  unfold token
  by_cases index : s.pos < s.tokens.size
  · have eq := h.unique (i := s.pos) (t := s.tokens[s.pos]) (by simp [index])
    simp [index,eq]
    omega
  · simp [Array.getElem?_eq_none (Nat.le_of_not_gt index),h.back]
    omega

private theorem lastItem (h : Steps (Item p) xs s ys t) : ∃ u, (token u).text = "}" ∧ t = advance u := by
  induction h with
  | done end_ => cases end_ with | done close => exact ⟨_,close,rfl⟩
  | more _ _ ih => exact ih

theorem Braces.ends (h : Braces p s xs t) (input : Terminal t.tokens) : t.pos < t.tokens.size := by
  obtain ⟨u,close,rfl⟩ := lastItem h.2
  have end_ : Terminal u.tokens := input
  have before : ¬u.tokens.size ≤ u.pos + 1 := by
    rw [←end_.marker,close]
    decide
  change u.pos+1 < u.tokens.size
  omega

theorem Block.framed : Framed Block := by
  intro s xs t h
  have f : Lifts Statement Statement (advance s) t := Lifts.id (p := Statement) Statement.framed
  exact (f.braces h).span

theorem Block.end_marker (h : Block s xs t) (input : Terminal s.tokens) :
    (token t).text = "<eof>" ↔ t.pos + 1 = s.tokens.size := by
  have same := (Block.framed h).tokens
  have final := same.symm ▸ input
  have bound := Braces.ends h final
  rw [Terminal.marker final,same]
  rw [same] at bound
  omega

theorem beginBody_plain : PlainNames (beginBody path ts collect) := by
  intro n named
  simpa [Named,beginBody,Cursor.hasPlace] using named

/-- The standalone reader is correct and complete for a scalar scan
    followed by the located block grammar, using every ordinary token. -/
theorem parseBody_source_iff : parseBody path text line collect = .ok (body,calls) ↔
    ∃ (ts : Array Token) (u : Cursor), Scan false path (.atPosition line 1) text.toList (.ok ts.toList) ∧
      Block (beginBody path ts collect) body u ∧ u.pos + 1 = ts.size ∧ u.collectedCalls.getD [] = calls := by
  rw [parseBody_iff]
  constructor
  · rintro ⟨ts,u,input,tree,eof,names⟩
    exact ⟨ts,u,lex_ok_iff.mp input,tree,(tree.end_marker (lex_terminal input)).mp eof,names⟩
  · rintro ⟨ts,u,scan,tree,last,names⟩
    have input := lex_ok_iff.mpr scan
    exact ⟨ts,u,input,tree,(tree.end_marker (lex_terminal input)).mpr last,names⟩

/-- All scanned tokens preceding the end marker derive the maintained
    block production under the ordinary grammar requirements. -/
theorem parseBody_syntax (forms : Grammar.Supplies g statementShapes)
    (read : parseBody path text line collect = .ok (body,calls)) :
    ∃ ts, Scan false path (.atPosition line 1) text.toList (.ok ts) ∧
      Grammar.Derives g Grammar.Lexical.vocabulary (.ref "block") ts.dropLast := by
  obtain ⟨ts,u,input,tree,last,_⟩ := parseBody_source_iff.mp read
  have grammar := (StatementShapes.block_tree forms beginBody_plain tree).2
  have bound : u.pos ≤ ts.size := by omega
  have full := grammar.slice bound
  have stop : ts.size - 1 = u.pos := by omega
  exact ⟨ts.toList,input,by simpa [beginBody,List.dropLast_eq_take,stop] using full⟩

end ViveProofs.Parser
