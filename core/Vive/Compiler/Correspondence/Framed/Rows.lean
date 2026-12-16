-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Token

/-! The control reader works on retained framed tokens. It splits off
    complete statement phrases and nested blocks before interpreting a
    single place, call or successor. Each delimiter keeps its original
    token, including the line and column that identify the authored site. -/
namespace Vive.Compiler.Correspondence.Framed

open Surface (Token)

abbrev Mark (text : String) := {t : Token // t.text = text}
abbrev Part := {t : Token // t.text ≠ "<indent>" ∧ t.text ≠ "<dedent>" ∧ t.text ≠ ";" ∧ t.text ≠ "<splice>"}
abbrev Phrase := List Part

def Phrase.tokens (xs : Phrase) : List Token := xs.map Subtype.val

inductive Row where
  | statement (words : Phrase) (stop : Mark ";")
  | block (head : Phrase) (start : Mark "<indent>") (body : List Row) (stop : Mark "<dedent>")
  | splice (site : Mark "<splice>")

mutual
  def Row.tokens : Row → List Token
    | .statement words stop => words.tokens ++ [stop.val]
    | .block head start body stop => head.tokens ++ [start.val] ++ spell body ++ [stop.val]
    | .splice site => [site.val]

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

private abbrev Enclosing := List (Current × Mark "<indent>")

private def opened : Enclosing → List Token
  | [] => []
  | (outer, start) :: rest => opened rest ++ outer.tokens ++ [start.val]

private structure Scan where
  current : Current := {}
  parents : Enclosing := []

private def Scan.tokens (s : Scan) := opened s.parents ++ s.current.tokens

private def Scan.push (s : Scan) (t : Token) : Option Scan :=
  let c := s.current
  if h : t.text = "<indent>" then some {parents := (c, ⟨t, h⟩) :: s.parents}
  else if h' : t.text = "<dedent>" then
    match s.parents, c.words with
    | (outer, start) :: rest, [] =>
      let row := Row.block outer.words.reverse start c.rows.reverse ⟨t, h'⟩
      some ⟨{rows := row :: outer.rows}, rest⟩
    | _, _ => none
  else if last : t.text = ";" then
    some {s with current := {rows := .statement c.words.reverse ⟨t, last⟩ :: c.rows}}
  else if cut : t.text = "<splice>" then
    match c.words with
    | [] => some {s with current := {rows := .splice ⟨t, cut⟩ :: c.rows}}
    | _ => none
  else some {s with current := {c with words := ⟨t, h, h', last, cut⟩ :: c.words}}

private theorem Scan.consumes {s : Scan} (h : s.push token = some t) : t.tokens = s.tokens ++ [token] := by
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
  split at h
  · split at h <;> try contradiction
    cases h
    simp_all [Scan.tokens, Current.tokens, spell_append, spell, Row.tokens, Phrase.tokens, List.append_assoc]
  · cases h
    simp [Scan.tokens, Current.tokens, Phrase.tokens, List.append_assoc]

private theorem scanned {s : Scan} {xs : List Token} (h : xs.foldlM Scan.push s = some t) : t.tokens = s.tokens ++ xs := by
  induction xs generalizing s with
  | nil => cases h; simp
  | cons x xs ih =>
    obtain ⟨u, first, rest⟩ := Option.bind_eq_some.mp h
    simp only [ih rest, Scan.consumes first, List.append_assoc, List.singleton_append]

/-- A framed body is one block followed by the end marker. -/
def block (tokens : Array Token) : Option (List Row) := do
  let s ← tokens.foldlM Scan.push {}
  match s.parents, s.current.rows, s.current.words with
  | [], [.block [] _ body _], [eof] => if eof.val.text == "<eof>" then some body else none
  | _, _, _ => none

/-- Each delimiter and phrase retains its exact tokens and source sites. -/
def BlockTokens (tokens : Array Token) (body : List Row) :=
  ∃ start : Mark "<indent>", ∃ stop : Mark "<dedent>", ∃ eof : Mark "<eof>",
    tokens.toList = start.val :: spell body ++ [stop.val, eof.val]

theorem block_tokens (read : block tokens = some body) : BlockTokens tokens body := by
  obtain ⟨s, scan, result⟩ := Option.bind_eq_some.mp read
  rw [←Array.foldlM_toList] at scan
  have equal := scanned scan
  split at result <;> try contradiction
  rename_i start rows stop eof parents items tail
  split at result <;> try contradiction
  rename_i end_
  cases result
  refine ⟨start, stop, ⟨eof.val, by simpa using end_⟩, ?_⟩
  simpa [Scan.tokens, opened, Current.tokens, parents, items, tail, spell, Row.tokens, Phrase.tokens] using equal.symm

private theorem scan_phrase (words : Phrase) (s : Scan) :
    words.tokens.foldlM Scan.push s = some {s with current.words := words.reverse ++ s.current.words} := by
  induction words generalizing s with
  | nil => rfl
  | cons w ws ih =>
    change (s.push w.val >>= (Phrase.tokens ws).foldlM Scan.push) = _
    simp [Scan.push,w.property,ih,List.append_assoc]

private theorem scan_rows (rows past : List Row) (parents : Enclosing) :
    (spell rows).foldlM Scan.push ⟨{rows := past},parents⟩ = some ⟨{rows := rows.reverse ++ past},parents⟩ := by
  match rows with
  | [] => rfl
  | .statement words stop :: rest =>
    simp [spell,Row.tokens,scan_phrase,Scan.push,stop.property,scan_rows rest,List.append_assoc]
  | .splice site :: rest =>
    simp [spell,Row.tokens,Scan.push,site.property,scan_rows rest,List.append_assoc]
  | .block words start body stop :: rest =>
    simp [spell,Row.tokens,scan_phrase,Scan.push,start.property,stop.property,
      scan_rows body,scan_rows rest,List.append_assoc]

theorem block_iff : block tokens = some body ↔ BlockTokens tokens body := by
  refine ⟨block_tokens,?_⟩
  rintro ⟨start,stop,eof,eq⟩
  unfold block
  rw [←Array.foldlM_toList,eq]
  simp [Scan.push,start.property,stop.property,eof.property,scan_rows]

theorem BlockTokens.unique (left : BlockTokens ts body) (right : BlockTokens ts other) : body = other :=
  Option.some.inj ((block_iff.mpr left).symm.trans (block_iff.mpr right))

end Vive.Compiler.Correspondence.Framed
