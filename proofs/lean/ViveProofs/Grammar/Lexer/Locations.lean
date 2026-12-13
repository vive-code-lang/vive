-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Scanning

/-! Reading token coordinates and failure sites from the source text.
    A visited boundary is reached by passing whole maximal spans, including
    trivia. Both lexer profiles place the final marker at the end of the
    actual source and every visible token at its original location. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Site Token lex lexMixed failAt)

/-- The source preceding this boundary consists of complete lexical spans. -/
inductive Visited (mode : Bool) : List Char → List Char → List Char → Prop
  | start : Visited mode source [] source
  | skip (best : Longest ((select mode c cs).form mode c) (c :: cs) piece rest)
      (nonempty : piece ≠ []) (tail : Visited mode rest before remaining) :
      Visited mode (c :: cs) (piece ++ before) remaining

theorem Visited.split (h : Visited mode src before rest) : src = before ++ rest := by
  induction h with
  | start => rfl
  | skip best _ _ ih => rw [best.split, ih, List.append_assoc]

private theorem visible_form (h : kind.visible) (best : Longest (Category.form kind mode c) src w rest) :
    Longest (Lexeme mode) src w rest := by
  cases kind <;> first | contradiction | exact best | skip
  obtain ⟨_,rfl,_,rfl,tail⟩ := best.valid
  rw [best.split]
  exact Lexeme.binary_longest tail rest

/-- A source token at the start of a maximal lexeme. -/
def Located (mode : Bool) (site : Site) (source : List Char) (t : Token) :=
  ∃ before c cs rest, Visited mode source before (c :: cs) ∧ (select mode c cs).visible ∧
    Longest (Lexeme mode) (c :: cs) t.text.toList rest ∧ t = (advance site before).token t.text

theorem Located.form (h : Located mode site source t) : Lexeme mode t.text.toList := by
  obtain ⟨_, _, _, _, _, _, best, _⟩ := h
  exact best.valid

theorem Located.source (h : Located mode site src t) :
    ∃ before rest, src = before ++ (t.text.toList ++ rest) ∧ t = (advance site before).token t.text := by
  obtain ⟨p, _, _, r, seen, _, best, eq⟩ := h
  exact ⟨p, r, by rw [seen.split, best.split], eq⟩

/-- The end marker is unique among tokens, including when mixed syntax
    contains a quoted spelling whose contents spell that marker. -/
theorem Lexeme.not_eof : ¬Lexeme mode "<eof>".toList := by
  change ¬Lexeme mode ['<','e','o','f','>']
  intro h
  cases h with
  | name n =>
    have no : ¬Lexical.Initial '<' := by unfold Lexical.Initial; decide
    exact no n.1
  | number n => exact (by decide : ¬Digit false '<') n.first
  | punctuation marks => cases marks
  | quoted _ q _ => exact (by decide : ¬Quote '<') q

def LocatedStream (mode : Bool) (site : Site) (source : List Char) (ts : List Token) :=
  ∃ body, ts = body ++ [(advance site source).token "<eof>"] ∧ ∀ t ∈ body, Located mode site source t

theorem LocatedStream.member (s : LocatedStream mode site source ts) (h : t ∈ ts) :
    t.text = "<eof>" ∨ Lexeme mode t.text.toList := by
  obtain ⟨_, rfl, valid⟩ := s
  rcases List.mem_append.mp h with head | tail
  · exact .inr (valid _ head).form
  · exact .inl (by rw [List.mem_singleton.mp tail]; rfl)

theorem LocatedStream.tokens (s : LocatedStream mode site source ts) :
    ts.getLast? = some ((advance site source).token "<eof>") ∧
      ∀ t ∈ ts.dropLast, t.text ≠ "<eof>" ∧ Located mode site source t := by
  obtain ⟨body, rfl, all⟩ := s
  refine ⟨by simp, ?_⟩
  rw [List.dropLast_concat]
  intro t m
  have present := all t m
  exact ⟨fun eq => Lexeme.not_eof (eq ▸ present.form), present⟩

theorem LocatedStream.eof_at (s : LocatedStream mode site source ts) {i : Nat} (at_ : ts[i]? = some t) :
    t.text = "<eof>" ↔ i + 1 = ts.length := by
  obtain ⟨body, rfl, all⟩ := s
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  simp only [List.length_append, List.length_singleton] at inside ⊢
  by_cases last : i = body.length
  · subst i
    simp at at_
    cases at_
    simp [Site.token]
  · have before : i < body.length := by omega
    have seen : body[i]? = some t := by simpa [List.getElem?_append, before] using at_
    have member := List.mem_of_getElem? seen
    have no : t.text ≠ "<eof>" := fun eq => Lexeme.not_eof (eq ▸ (all t member).form)
    simp [no, last]

theorem LocatedStream.back (h : LocatedStream mode site src (Array.toList ts)) :
    ts.back?.map (·.text) = some "<eof>" := by
  rw [←Array.getLast?_toList, h.tokens.1]
  rfl

private theorem LocatedStream.next (best : Longest ((select mode c cs).form mode c) (c :: cs) piece rest)
    (live : piece ≠ []) (tail : LocatedStream mode (advance site piece) rest ts) :
    LocatedStream mode site (c :: cs) ((select mode c cs).keep site piece ++ ts) := by
  obtain ⟨body, rfl, all⟩ := tail
  let kind := select mode c cs
  refine ⟨kind.keep site piece ++ body, ?_, ?_⟩
  · have positions : advance (advance site piece) rest = advance site (c :: cs) := by
      rw [best.split, advance_append]
    rw [positions, List.append_assoc]
  · intro t m
    rcases List.mem_append.mp m with new | seen
    · unfold Category.keep at new
      split at new
      · rename_i shown
        cases List.mem_singleton.mp new
        have best := visible_form shown best
        exact ⟨[], c, cs, rest, .start, shown, best, rfl⟩
      · contradiction
    · obtain ⟨p, a, as, tail, after, keep, match_, eq⟩ := all t seen
      exact ⟨piece ++ p, a, as, tail, .skip best live after, keep, match_, by rw [advance_append]; exact eq⟩

def RejectedAt (mode : Bool) (path : String) (site : Site) (src : List Char) (err : String) :=
  ∃ before c cs, Visited mode src before (c :: cs) ∧ Missing ((select mode c cs).form mode c) (c :: cs) ∧
    failAt path (advance site before) "S_SYNTAX" ((select mode c cs).message c) = (.error err : Except String Unit)

theorem Scan.locations (h : Scan mode path site source result) :
    match result with
    | .ok ts => LocatedStream mode site source ts
    | .error err => RejectedAt mode path site source err := by
  induction h with
  | eof => exact ⟨[], rfl, by simp⟩
  | reject m => exact ⟨[], _, _, .start, m, rfl⟩
  | @consume c cs piece rest site result best live tail ih =>
    cases result with
    | ok ts => exact LocatedStream.next best live ih
    | error err =>
      obtain ⟨p, a, as, visited, missing, detail⟩ := ih
      exact ⟨piece ++ p, a, as, .skip best live visited, missing, by rw [advance_append]; exact detail⟩

theorem lex_located (h : lex path source line = .ok ts) :
    LocatedStream false (.atPosition line 1) source.toList ts.toList := (lex_ok_iff.mp h).locations

theorem lexMixed_located (h : lexMixed path source line = .ok ts) :
    LocatedStream true (.atPosition line 1) source.toList ts.toList := (lexMixed_ok_iff.mp h).locations

theorem lex_back (h : lex path source line = .ok ts) : ts.back?.map (·.text) = some "<eof>" :=
  (lex_located h).back

theorem lexMixed_back (h : lexMixed path source line = .ok ts) : ts.back?.map (·.text) = some "<eof>" :=
  (lexMixed_located h).back

theorem lex_eof_iff (h : lex path source line = .ok ts) {i : Nat} (at_ : ts[i]? = some t) :
    t.text = "<eof>" ↔ i + 1 = ts.size :=
  (lex_located h).eof_at (by simpa using at_)

theorem lexMixed_eof_iff (h : lexMixed path source line = .ok ts) {i : Nat} (at_ : ts[i]? = some t) :
    t.text = "<eof>" ↔ i + 1 = ts.size :=
  (lexMixed_located h).eof_at (by simpa using at_)

theorem lex_member (h : lex path source line = .ok ts) (m : t ∈ ts.toList) :
    t.text = "<eof>" ∨ Lexeme false t.text.toList := (lex_located h).member m

theorem lexMixed_member (h : lexMixed path source line = .ok ts) (m : t ∈ ts.toList) :
    t.text = "<eof>" ∨ Lexeme true t.text.toList := (lexMixed_located h).member m

theorem lex_rejection (h : lex path source line = .error e) :
    RejectedAt false path (.atPosition line 1) source.toList e := (lex_error_iff.mp h).locations

theorem lexMixed_rejection (h : lexMixed path source line = .error e) :
    RejectedAt true path (.atPosition line 1) source.toList e := (lexMixed_error_iff.mp h).locations

end ViveProofs.Grammar.Lexer
