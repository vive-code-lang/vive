-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Cursor
import ViveProofs.Grammar.Lexer.Locations

/-! Position of the unique terminal marker in an array of located
    tokens. Lookahead beyond the array yields that marker. -/
namespace ViveProofs.Parser
open Vive.Surface
open Grammar.Lexer

/-- The final token supplies the EOF spelling for cursor lookahead. -/
def EndMarker (tokens : Array Token) := tokens.back?.map (·.text) = some "<eof>"

structure Terminal (tokens : Array Token) : Prop where
  last : tokens.back?.map (·.text) = some "<eof>"
  unique : ∀ {t} {i : Nat}, tokens[i]? = some t → (t.text = "<eof>" ↔ i + 1 = tokens.size)

theorem lex_terminal (h : lex path source line = .ok ts) : Terminal ts := ⟨lex_back h,lex_eof_iff h⟩

theorem EndMarker.back (last : EndMarker ts) : ts.back!.text = "<eof>" := by
  unfold EndMarker at last
  unfold Array.back? at last
  by_cases at_ : ts.size - 1 < ts.size
  · simpa [Array.back!, getElem!_pos ts (ts.size - 1) at_, at_] using last
  · simp [Array.getElem?_eq_none (Nat.le_of_not_gt at_)] at last

theorem EndMarker.fallback (h : EndMarker ts) : Cursor.terminal ts = ts.back! := by
  obtain ⟨t,hit,eof⟩ := Option.map_eq_some.mp h
  simp [Cursor.terminal, Array.back!_eq_back?, hit, ←eof]

theorem Terminal.back (h : Terminal ts) : ts.back!.text = "<eof>" := EndMarker.back h.last

theorem EndMarker.before (h : EndMarker ts) (valid : i < ts.size) (other : ts[i]!.text ≠ "<eof>") : i+1 < ts.size := by
  by_cases last : i = ts.size-1
  · rw [last] at other
    exact False.elim (other h.back)
  · omega

theorem EndMarker.next (h : EndMarker s.tokens) (span : Span s t) : EndMarker t.tokens :=
  span.tokens.symm ▸ h

/-- The cursor's fallback beyond the array is the final marker as well. -/
theorem Terminal.marker (h : Terminal s.tokens) :
    (token s).text = "<eof>" ↔ s.tokens.size ≤ s.pos + 1 := by
  unfold token
  by_cases index : s.pos < s.tokens.size
  · have eq := h.unique (i := s.pos) (t := s.tokens[s.pos]) (by simp [index])
    simp [index,eq]
    omega
  · simp [Array.getElem?_eq_none (Nat.le_of_not_gt index),Cursor.terminal]
    omega

theorem Terminal.member (h : Terminal s.tokens) : token s i ∈ s.tokens.toList := by
  unfold token
  cases hit : s.tokens[s.pos+i]? with
  | some t => exact Array.mem_toList.mpr (Array.mem_of_getElem? hit)
  | none =>
    rw [EndMarker.fallback h.last, Array.back!_eq_back?]
    cases last : s.tokens.back? with
    | some t => exact Array.mem_toList.mpr (Array.mem_of_getElem? last)
    | none => have empty := h.last; simp [last] at empty

theorem Terminal.next (h : Terminal s.tokens) (span : Span s t) : Terminal t.tokens :=
  span.tokens.symm ▸ h

def remaining (s : Cursor) := s.tokens.size - s.pos

theorem Span.available (span : Span s t) : remaining t ≤ remaining s := by
  unfold remaining
  rw [span.tokens]
  exact Nat.sub_le_sub_left span.forward _

theorem EndMarker.smaller (h : EndMarker s.tokens) (live : (token s).text ≠ "<eof>")
    (span : Span (advance s) t) : remaining t < remaining s := by
  have valid : s.pos < s.tokens.size := by
    by_cases pos : s.pos < s.tokens.size
    · exact pos
    · simp [token,Array.getElem?_eq_none (Nat.le_of_not_gt pos),h.fallback,h.back] at live
  have same := (Span.advance.trans span).tokens
  have forward : s.pos+1 ≤ t.pos := span.forward
  unfold remaining
  rw [same]
  omega

theorem Terminal.smaller (h : Terminal s.tokens) (live : (token s).text ≠ "<eof>")
    (span : Span (advance s) t) : remaining t < remaining s := EndMarker.smaller h.last live span

end ViveProofs.Parser
