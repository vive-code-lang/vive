-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Phrases
import Vive.Compiler.Correspondence.Commands

/-! The binder, interval endpoints, view or table row are read from a
    single lexical header. Its traversal site keeps the parse witness. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token Parse)

inductive Sequence where
  | range (first stop : Expr)
  | view (source : Expr)
  | table (name : String) (index : Expr)

def Sequence.parse : Parse Sequence := do
  let source ← Surface.expression
  if ← Surface.accept ".." then return .range source (← Surface.expression)
  if let .index (.field (.name t) f) _ row := source then
    if f.text == "rows" then return .table t.text row
  return .view source

def binderToken (p : Part) : Token := {p.val with text := Surface.Frame.symbolText p.val}

def rangeHead (ctx : SyntaxContext) (header : Phrase) : Core.Result (Token × Sequence) := do
  let key :: marker :: tail := header | throw "expected a traversal header"
  if marker.val.text = "in" then
    return (binderToken key, ← Phrase.read ctx tail Sequence.parse)
  throw "expected 'in' after the range binder"

theorem rangeHead_written (run : rangeHead ctx header = .ok (binder, source)) :
    ∃ key marker tail, header = key :: marker :: tail ∧ marker.val.text = "in" ∧
      binderToken key = binder ∧ Phrase.read ctx tail Sequence.parse = .ok source := by
  cases header with
  | nil => contradiction
  | cons a xs =>
    cases xs with
    | nil => contradiction
    | cons b ys =>
      simp only [rangeHead] at run
      split at run
      · rename_i marker
        obtain ⟨seq, chosen, eq⟩ := Core.Result.bind_ok run
        cases eq
        exact ⟨a, b, ys, rfl, marker, rfl, chosen⟩
      · contradiction

structure RangeSite where
  header : Phrase
  parser : SyntaxContext
  source : Sequence
  count : Surface.Frame.CountLoop
  parses : rangeHead parser header = .ok (count.binder, source)

end Vive.Compiler.Correspondence.Framed
