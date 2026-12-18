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

def scope (ambient : Option (Array String)) (xs : List Token) (base := vocabulary) : Vocabulary Token :=
  match ambient with
  | none => base
  | some names =>
    let ts := xs.toArray
    let scopes := intervals ts
    { base with token := fun kind t =>
        if kind != "BOUND-NAME" then base.token kind t else
          let name := Frame.Family.operandKey t.text
          names.contains name || (position? ts t).any fun i =>
            scopes.any fun s => s.first ≤ i && i < s.stop && s.names.contains name }

@[simp] theorem literal : (scope ambient xs base).literal = base.literal := by
  cases ambient <;> rfl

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
