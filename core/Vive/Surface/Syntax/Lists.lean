-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Cursor

/-! Delimited lists shared by declarations and expressions. -/
namespace Vive.Surface

open scoped Pass.Recursion

/-- A nonempty list. A comma commits the parser to one more item. -/
@[specialize] def Parser.commaList (item : Parse α) : Parse (Array α) := do
  let mut xs := #[← item]
  while ← accept "," do xs := xs.push (← item)
  return xs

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
  let args ← Parser.commaList read
  expect ")"
  return args

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.arguments_mono {γ : Type} [PartialOrder γ]
    (read : γ → Parse Expr) (hf : monotone read) : monotone (fun k => Parser.arguments (read k)) := by
  unfold Parser.arguments Parser.commaList
  repeat' first | assumption | apply monotone_const | monotonicity

namespace Parser

@[specialize] def parens (item : Parse α) : Parse (Array α) := do
  expect "("
  arguments item

def namesInParens := parens (memberName "an input")

/-- Read consecutive items up to the first token outside the sequence. -/
@[specialize] def manyWhile (more : Token → Bool) (item : Parse α) : Parse (Array α) := do
  let mut items := #[]
  while more (← peek) do items := items.push (← item)
  return items

/-- Retain the exact input prefix selected by a two-token lookahead. -/
@[specialize] def takePrefix (keep : Token → Token → Bool) : Parse (Array Token) := do
  let s ← get
  while keep (← peek) (← peekAt 1) do discard take
  return s.tokens.extract s.pos (← get).pos

end Parser

end Vive.Surface
