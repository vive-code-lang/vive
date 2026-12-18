-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Layout
import Vive.Surface.Frame.Family.Header

/-! Literal terminals keep their spelling in a template. A bound operand
    names a formal or a static binding at its authored position. -/
namespace ViveProofs.Grammar.Layout.Template
open Vive.Surface

structure Interval where
  first : Nat
  stop : Nat
  names : Array String

private def close? (ts : Array Token) (first : Nat) := Id.run do
  let mut depth := 0
  for k in [first:ts.size] do
    match ts[k]!.text with
    | "<indent>" => depth := depth+1
    | "<dedent>" => if depth == 0 then return some k else depth := depth-1
    | _ => pure ()
  return none

/-- A static local starts after its initializer. A loop starts at
    the indent following its selector, which can span several lines. -/
def interval? (ts : Array Token) (i : Nat) : Option Interval := do
  guard (ts[i]?.any (·.text == "static") && (i == 0 || marker ts[i-1]!))
  if ts[i+2]?.any (·.text == ":=") then
    let (name,c) ← (Frame.StaticWord.binder "" ts i).toOption
    for j in [c.pos:ts.size] do
      if ts[j]!.text == "<newline>" then
        return ⟨j+1, (close? ts (j+1)).getD ts.size, #[name]⟩
    none
  guard (ts[i+1]?.any fun t => t.text == "for" || t.text == "expand")
  let (b,s) ← (Pass.finish (Frame.Family.binders true <* expect "in") {path := "",tokens := ts,pos := i+2}).toOption
  let start := if ts[s.pos]?.any (·.text == "[") then Frame.Template.bracketEnd ts s.pos 0 else s.pos
  for j in [start:ts.size] do
    if marker ts[j]! then
      guard (ts[j]!.text == "<newline>" && ts[j+1]?.any (·.text == "<indent>"))
      let first := j+2
      return ⟨first, ← close? ts first, b.names.filter (· != "_")⟩
  none

def intervals (ts : Array Token) := (List.range ts.size).filterMap (interval? ts)

def position? (ts : Array Token) (t : Token) :=
  ts.findIdx? fun w => w.line == t.line && w.column == t.column && w.text == t.text

def previous? (ts : Array Token) (t : Token) : Option Token := do
  let i+1 ← position? ts t | none
  ts[i]?

def scope (ambient : Option (Array String)) (xs : List Token) (base := vocabulary) : Vocabulary Token :=
  let ts := xs.toArray
  let read := fun kind t =>
    if kind != "FRAME-TAIL" then base.token kind t else
      Lexical.frameTail t && (previous? ts t).any fun prev => prev.line == t.line && prev.endColumn == t.column
  let base := {base with token := read}
  match ambient with
  | none => base
  | some names =>
    let scopes := intervals ts
    { base with token := fun kind t =>
        if kind != "BOUND-NAME" then base.token kind t else
          let name := Frame.Family.operandKey t.text
          names.contains name || (position? ts t).any fun i =>
            scopes.any fun s => s.first ≤ i && i < s.stop && s.names.contains name }

@[simp] theorem literal : (scope ambient xs base).literal = base.literal := by
  cases ambient <;> rfl

theorem frame_tail_iff :
    (scope ambient xs base).token "FRAME-TAIL" t ↔ Lexical.frameTail t ∧
      ∃ prev ∈ previous? xs.toArray t, prev.line = t.line ∧ prev.endColumn = t.column := by
  cases ambient <;> cases h : previous? xs.toArray t <;> simp [scope,h]

private theorem transfer {src dst : Vocabulary Token} (h : Derives g src r ts) (lit : src.literal = dst.literal)
    (token : ∀ kind t, src.token kind t → dst.token kind t) : Derives g dst r ts := by
  induction h with
  | literal ok => exact .literal (lit ▸ ok)
  | token ok => exact .token (token _ _ ok)
  | ref hit _ ih => exact .ref hit ih
  | seq _ _ l r => exact .seq l r
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | absent => exact .absent
  | present _ ih => exact .present ih
  | nil => exact .nil
  | more _ _ l r => exact .more l r

theorem carry (h : Derives g base r ts) (free : ∀ t, base.token "FRAME-TAIL" t = false) :
    Derives g (scope none xs base) r ts := by
  apply transfer h
  · rfl
  intro kind t ok
  by_cases tail : kind = "FRAME-TAIL"
  · simp [tail,free] at ok
  · simp [scope,tail,ok]

/-- Whole-file composition keeps the spelling of each token. Its source
    interval carries the derivation that checks the preceding column. -/
def spellings : Vocabulary Token :=
  {vocabulary with token := fun kind t =>
    if kind != "FRAME-TAIL" then vocabulary.token kind t else Lexical.frameTail t}

theorem project (h : Derives g (scope none xs) r ts) : Derives g spellings r ts := by
  apply transfer h
  · rfl
  intro kind t ok
  by_cases tail : kind = "FRAME-TAIL" <;> simp [spellings,scope,tail] at ok ⊢
  · exact ok.1
  · exact ok

/-- An inner binding is visible only in its lexical interval.
    Its selector or initializer still sees the enclosing scope. -/
theorem bound_iff :
    (scope (some names) xs base).token "BOUND-NAME" t ↔
    let key := Frame.Family.operandKey t.text
    key ∈ names ∨ ∃ i s, position? xs.toArray t = some i ∧
      (∃ j < xs.length, interval? xs.toArray j = some s) ∧ s.first ≤ i ∧ i < s.stop ∧ key ∈ s.names := by
  cases h : position? xs.toArray t <;>
    simp [scope,h,List.any_eq_true,and_assoc]
  simp [intervals,List.mem_filterMap,List.mem_range]

end ViveProofs.Grammar.Layout.Template
