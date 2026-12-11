-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands.Words

/-! The control reader works on retained framed tokens. It splits off
    complete statement phrases and nested blocks before interpreting a
    single place, call or successor. Each delimiter keeps its original
    token, including the line and column that identify the authored site. -/
namespace Vive.Compiler.Correspondence.Framed

open Surface (Token)

abbrev Mark (text : String) := {t : Token // t.text = text}
abbrev Part := {t : Token // t.text ≠ "{" ∧ t.text ≠ "}" ∧ t.text ≠ ";"}
abbrev Phrase := List Part

def Phrase.tokens (xs : Phrase) : List Token := xs.map Subtype.val

inductive Row where
  | label (name : Part) (colon : Mark ":")
  | statement (words : Phrase) (stop : Mark ";")
  | block (head : Phrase) (start : Mark "{") (body : List Row) (stop : Mark "}")

mutual
  def Row.tokens : Row → List Token
    | .label name colon => [name, colon]
    | .statement words stop => words.tokens ++ [stop.val]
    | .block head start body stop => head.tokens ++ [start.val] ++ spell body ++ [stop.val]

  def spell : List Row → List Token
    | [] => []
    | r :: rest => r.tokens ++ spell rest
end

private theorem spell_append (xs ys : List Row) : spell (xs ++ ys) = spell xs ++ spell ys := by
  induction xs <;> simp_all [spell, List.append_assoc]

private structure Current where
  words : Phrase := []
  rows : List Row := []

private def Current.tokens (s : Current) : List Token :=
  spell s.rows.reverse ++ Phrase.tokens s.words.reverse

private abbrev Enclosing := List (Current × Mark "{")

private def opened : Enclosing → List Token
  | [] => []
  | (outer, start) :: rest => opened rest ++ outer.tokens ++ [start.val]

private structure Scan where
  current : Current := {}
  parents : Enclosing := []

private def Scan.tokens (s : Scan) := opened s.parents ++ s.current.tokens

private def ordinary (s : Current) (word : Part) (typed : Bool) : Current :=
  match s.words with
  | [name] =>
    if h : word.val.text = ":" ∧ typed = false then {rows := .label name ⟨word.val, h.1⟩ :: s.rows}
    else {s with words := word :: s.words}
  | _ => {s with words := word :: s.words}

private def Scan.push (s : Scan) (t : Token) (typed : Bool) : Option Scan :=
  let c := s.current
  if h : t.text = "{" then some {parents := (c, ⟨t, h⟩) :: s.parents}
  else if h' : t.text = "}" then
    match s.parents, c.words with
    | (outer, start) :: rest, [] =>
      let row := Row.block outer.words.reverse start c.rows.reverse ⟨t, h'⟩
      some ⟨{rows := row :: outer.rows}, rest⟩
    | _, _ => none
  else if last : t.text = ";" then
    some {s with current := {rows := .statement c.words.reverse ⟨t, last⟩ :: c.rows}}
  else some {s with current := ordinary c ⟨t, h, h', last⟩ typed}

private theorem ordinary_tokens (s : Current) (word : Part) :
    (ordinary s word typed).tokens = s.tokens ++ [word.val] := by
  unfold ordinary
  split <;> first | split | skip
  all_goals simp_all [Current.tokens, Phrase.tokens, spell_append, spell, Row.tokens, List.append_assoc]

private theorem Scan.consumes {s : Scan} (h : s.push token typed = some t) : t.tokens = s.tokens ++ [token] := by
  simp only [Scan.push] at h
  split at h
  · cases h
    simp [Scan.tokens, opened, Current.tokens, spell, Phrase.tokens, List.append_assoc]
  split at h
  · split at h <;> try contradiction
    cases h
    simp_all [Scan.tokens, opened, Current.tokens, spell_append, spell, Row.tokens, Phrase.tokens, List.append_assoc]
  split at h
  · cases h
    simp [Scan.tokens, Current.tokens, spell_append, spell, Row.tokens, Phrase.tokens, List.append_assoc]
  · cases h
    simp [Scan.tokens, ordinary_tokens, List.append_assoc]

private def scan (input : Array Token) (i : Nat) : List Token → Scan → Option Scan
  | [], s => some s
  | x :: xs, s => do
    let typed := x.text == ":" && (s.current.words matches [_]) &&
      (Surface.Frame.Logical.typedInitializer? input (i-1)).isSome
    scan input (i+1) xs (← s.push x typed)

private theorem scanned {s : Scan} (h : scan input i xs s = some t) : t.tokens = s.tokens ++ xs := by
  induction xs generalizing s i with
  | nil => cases h; simp
  | cons x xs ih =>
    obtain ⟨u, first, rest⟩ := Option.bind_eq_some.mp h
    simp only [ih rest, Scan.consumes first, List.append_assoc, List.singleton_append]

/-- A framed body is one block followed by the end marker. -/
def block (tokens : Array Token) : Option (List Row) := do
  let s ← scan tokens 0 tokens.toList {}
  match s.parents, s.current.rows, s.current.words with
  | [], [.block [] _ body _], [eof] => if eof.val.text == "<eof>" then some body else none
  | _, _, _ => none

/-- Every token in an accepted interpretation comes from the retained
    body, once, in source order. Each phrase ends at its delimiter. -/
theorem block_tokens (read : block tokens = some body) :
    ∃ start : Mark "{", ∃ stop : Mark "}", ∃ eof : Mark "<eof>",
      tokens.toList = start.val :: spell body ++ [stop.val, eof.val] := by
  obtain ⟨s, scan, result⟩ := Option.bind_eq_some.mp read
  have equal := scanned scan
  split at result <;> try contradiction
  rename_i start rows stop eof parents items tail
  split at result <;> try contradiction
  rename_i end_
  cases result
  refine ⟨start, stop, ⟨eof.val, by simpa using end_⟩, ?_⟩
  simpa [Scan.tokens, opened, Current.tokens, parents, items, tail, spell, Row.tokens, Phrase.tokens] using equal.symm

end Vive.Compiler.Correspondence.Framed
