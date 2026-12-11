-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Cursor

/-! Delimited lists, blocks and patterns shared by declarations and bodies. -/
namespace Vive.Surface

open scoped Pass.Recursion

def Parser.patternPayloads : Parse (Array Token) := do
  unless ← accept "(" do return #[]
  if (← peek).text == ")" then syntaxError (← peek) "nullary patterns use the bare alternative name, without parentheses"
  let mut names := #[← identifier]
  while ← accept "," do names := names.push (← identifier)
  expect ")"
  return names

def Parser.closeBlock (opening : Token) : Parse Bool := do
  let t ← peek
  if ["<eof>","module","import","pub","domain","sum","resource"].contains t.text ||
      (t.text == "core" && (← peekAt 1).text == "{") then
    let where_ := if t.text == "<eof>" then "end of input" else "'" ++ t.text ++ "'"
    syntaxError t s!"expected '}}' before {where_} (block opened at {opening.line}:{opening.column})"
  accept "}"

/-- Read the items of a braced block, keeping the opening location
    for errors at a missing close. -/
@[inline] def Parser.braces (item : Parse α) : Parse (Array α) := do
  let opening ← peek
  expect "{"
  let mut items := #[]
  while !(← Parser.closeBlock opening) do items := items.push (← item)
  return items

/-- All three match forms have the same nonempty arm list and pattern
    headers. Statement and value forms interpret their bodies separately. -/
@[inline] def Parser.matchArms (body : Token → Array Token → Token → Parse α) : Parse (Array α) := do
  let opening ← peek
  let arms ← Parser.braces do
    let tag ← identifier
    let names ← Parser.patternPayloads
    let arrow ← peek
    expect "=>"
    body tag names arrow
  if arms.isEmpty then syntaxError opening "match requires at least one arm"
  return arms

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.braces_mono {γ α : Type} [PartialOrder γ]
    (item : γ → Parse α) (hf : monotone item) : monotone (fun k => Parser.braces (item k)) := by
  unfold Parser.braces
  repeat' first | assumption | apply monotone_const | monotonicity

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.matchArms_mono {γ α : Type} [PartialOrder γ]
    (body : γ → Token → Array Token → Token → Parse α) (hf : monotone body) :
    monotone (fun k => Parser.matchArms (body k)) := by
  unfold Parser.matchArms
  repeat' first | assumption | apply monotone_const | monotonicity
  exact fun a b h => hf a b h _ _ _

/-- Read the ordered elements of an array or a local byte descriptor table. -/
@[inline] def Parser.brackets (read : Parse Expr) : Parse Expr := do
  let opening ← take
  let mut items := #[]
  while !(← accept "]") do
    let t ← peek
    if t.text == "<eof>" then syntaxError t "expected ']'"
    items := items.push (← read)
    let _ ← accept ","
  return .call {opening with text := "[]"} items

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.brackets_mono {γ : Type} [PartialOrder γ]
    (read : γ → Parse Expr) (hf : monotone read) : monotone (fun k => Parser.brackets (read k)) := by
  unfold Parser.brackets
  repeat' first | assumption | apply monotone_const | monotonicity

@[inline] def Parser.arguments (read : Parse α) : Parse (Array α) := do
  if ← accept ")" then return #[]
  let mut args := #[]
  repeat
    args := args.push (← read)
    unless ← accept "," do break
  expect ")"
  return args

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.arguments_mono {γ : Type} [PartialOrder γ]
    (read : γ → Parse Expr) (hf : monotone read) : monotone (fun k => Parser.arguments (read k)) := by
  unfold Parser.arguments
  repeat' first | assumption | apply monotone_const | monotonicity

namespace Parser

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

end Parser

end Vive.Surface
