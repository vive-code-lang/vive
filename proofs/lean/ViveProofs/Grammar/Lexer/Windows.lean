-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.ParserInput
import ViveProofs.Grammar.Lexer.Locations

/-! Two tokens in stream order delimit one exact window of the original
    Unicode text. It includes the complete first and last lexemes and
    all intervening characters, including trivia. -/
namespace ViveProofs.Grammar.Lexer

open Vive.Surface (Site Token)

def Window (site : Site) (source : List Char) (a b : Token) :=
  ∃ pre gap post, source = pre ++ a.text.toList ++ gap ++ b.text.toList ++ post ∧
    a.toSite = advance site pre ∧ b.toSite = advance site (pre ++ a.text.toList ++ gap)

theorem Window.extend (h : Window (advance base piece) tail a b) : Window base (piece++tail) a b := by
  obtain ⟨pre,gap,post,eq,first,last⟩ := h
  refine ⟨piece++pre,gap,post,?_,?_,?_⟩
  · simp only [eq,List.append_assoc]
  · simpa only [advance_append] using first
  · simpa only [advance_append] using last

def Ordered (site : Site) (src : List Char) (tokens : List Token) :=
  tokens.Pairwise fun a b => b.text ≠ "<eof>" → Window site src a b

private theorem first {piece : List Char} (tail : LocatedStream mode (advance site piece) src ts)
    (mem : b ∈ ts) (real : b.text ≠ "<eof>") :
    Window site (piece++src) (site.token (String.mk piece)) b := by
  obtain ⟨body,rfl,loc⟩ := tail
  rcases List.mem_append.mp mem with m | end_
  · obtain ⟨gap,post,eq,t⟩ := (loc b m).source
    refine ⟨[],gap,post,?_,rfl,?_⟩
    · change piece ++ src = ([] ++ piece) ++ gap ++ b.text.toList ++ post
      simp only [eq,List.nil_append,List.append_assoc]
    · change b.toSite = advance site (piece++gap)
      rw [advance_append]
      exact congrArg Token.toSite t
  · exact (real (by rw [List.mem_singleton.mp end_];rfl)).elim

theorem Scan.windows (h : Scan mode path site src result) :
    match result with
    | .ok ts => Ordered site src ts
    | .error _ => True := by
  induction h with
  | eof => simp [Ordered]
  | reject miss => trivial
  | @consume c cs piece rest site result best _ tail ih =>
    cases result with
    | error _ => trivial
    | ok ts =>
      have keep : Ordered site (piece++rest) ts :=
        List.Pairwise.imp (fun seg real => (seg real).extend) ih
      change Ordered site (c::cs) ((select mode c cs).keep site piece ++ ts)
      rw [best.split]
      unfold Category.keep
      split
      · exact .cons (fun _ mem real => first tail.locations mem real) keep
      · exact keep

theorem ParserInput.windows (h : ParserInput path text mode ts) : Ordered (.atPosition 1 1) text.toList ts.toList := by
  rcases h with scan | ⟨_,scan,_⟩ <;> exact scan.windows

theorem Ordered.window {ts : Array Token} (h : Ordered site src ts.toList) {i j : Nat} (lt : i < j)
    (first : ts[i]? = some a) (last : ts[j]? = some b) (real : b.text ≠ "<eof>") :
    Window site src a b := by
  rw [←Array.getElem?_toList] at first last
  obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨r,rfl⟩ := List.getElem?_eq_some_iff.mp last
  exact List.pairwise_iff_getElem.mp h _ _ l r lt real

theorem ParserInput.window (h : ParserInput path text mode ts) {i j : Nat} (lt : i < j)
    (first : ts[i]? = some a) (last : ts[j]? = some b) (real : b.text ≠ "<eof>") :
    Window (.atPosition 1 1) text.toList a b := h.windows.window lt first last real

end ViveProofs.Grammar.Lexer
