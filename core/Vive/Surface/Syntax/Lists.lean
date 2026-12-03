-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax

/-! Stateful list readers shared by declarations and operation clauses. -/
namespace Vive.Surface.Parser
open scoped Pass.Recursion

def duplicate (t : Token) (what : String) : Parse α :=
  parseError t "S_DUPLICATE" what

/-- A nonempty list. A comma commits the parser to one more item. -/
@[specialize] def commaList (item : Parse α) : Parse (Array α) := do
  let mut xs := #[← item]
  while ← accept "," do xs := xs.push (← item)
  return xs

@[specialize] def parens (item : Parse α) : Parse (Array α) := do
  expect "("
  if ← accept ")" then return #[]
  let xs ← commaList item
  expect ")"
  return xs

def namesInParens := parens identifier

@[specialize] def claimBy (seen : Std.HashSet String) (xs : Array α) (key : α → Token)
    (message : Token → String) : Parse (Std.HashSet String) :=
  xs.foldlM (init := seen) fun prior x => do
    let name := key x
    if prior.contains name.text then duplicate name (message name)
    return prior.insert name.text

/-- Collect the published values in order while threading the reader's
auxiliary state. A hidden entry updates only that state. -/
@[specialize] def collect (more : Token → Bool) (initial : β) (read : β → Parse (Option α × β)) :
    Parse (Array α × β) := do
  let mut state := initial
  let mut xs := #[]
  while more (← peek) do
    let (value,updated) ← read state
    state := updated
    if let some x := value then xs := xs.push x
  return (xs,state)

/-- Read consecutive items up to the first token outside the sequence. -/
@[specialize] def manyWhile (more : Token → Bool) (item : Parse α) : Parse (Array α) := do
  return (← collect more () (fun _ => do return (some (← item),()))).1

/-- Retain the exact input prefix selected by a two-token lookahead. -/
@[specialize] def takePrefix (keep : Token → Token → Bool) : Parse (Array Token) := do
  let s ← get
  while keep (← peek) (← peekAt 1) do discard take
  return s.tokens.extract s.pos (← get).pos

open Lean.Order in
@[partial_fixpoint_monotone] theorem collect_mono {α β γ : Type} [PartialOrder γ]
    (more : Token → Bool) (initial : β) (item : γ → β → Parse (Option α × β)) (h : monotone item) :
    monotone (fun k => collect more initial (item k)) := by
  unfold collect
  repeat' first | assumption | apply monotone_const | monotonicity
  exact fun a b le => h a b le _

end Vive.Surface.Parser
