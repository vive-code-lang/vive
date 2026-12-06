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
  | indexed (item : Token) (source : Expr)
  | table (name : String) (index : Expr)

def Sequence.parse : Parse Sequence := do
  let first ← Surface.peek
  let source ← if first.text == ".." then pure (.literal first.toSite 0) else Surface.expression
  if ← Surface.accept ".." then return .range source (← Surface.expression)
  if let .index (.field (.name t) f) _ row := source then
    if f.text == "rows" then return .table t.text row
  return .view source

def binderToken (p : Part) : Token := {p.val with text := Surface.Frame.symbolText p.val}

private def remaining (ctx : SyntaxContext) (after_ : Phrase) : Core.Result Sequence :=
  match after_ with
  | marker :: tail =>
    if marker.val.text = "in" then Phrase.read ctx tail Sequence.parse else
    match tail with
    | item :: key :: rest =>
      if marker.val.text = "," ∧ key.val.text = "in" then do
        return .indexed (binderToken item) (← Phrase.read ctx rest Surface.expression)
      else throw "expected ',' and 'in' around the second range binder"
    | _ => throw "expected 'in' after the range binder"
  | [] => throw "expected a traversal source"

def rangeHead (ctx : SyntaxContext) (header : Phrase) : Core.Result (Token × Sequence) := do
  let key :: tail := header | throw "expected a traversal header"
  return (binderToken key, ← remaining ctx tail)

inductive SourceShape (ctx : SyntaxContext) : Phrase → Sequence → Prop
  | single (hi : marker.val.text = "in") (read_ : Phrase.read ctx tail Sequence.parse = .ok source) :
      SourceShape ctx (marker::tail) source
  | indexed (sep : comma.val.text = ",") (hi : marker.val.text = "in")
      (read_ : Phrase.read ctx tail Surface.expression = .ok source) :
      SourceShape ctx (comma::item::marker::tail) (.indexed (binderToken item) source)

private theorem remaining_shape (read_ : remaining ctx terms = .ok source) : SourceShape ctx terms source := by
  unfold remaining at read_
  split at read_
  · split at read_
    · exact .single (by assumption) read_
    · split at read_
      · split at read_
        · rename_i valid
          obtain ⟨v,parsed,eq⟩ := Core.Result.bind_ok read_
          cases eq
          exact .indexed valid.1 valid.2 parsed
        · contradiction
      · contradiction
  · contradiction

theorem rangeHead_written (run : rangeHead ctx header = .ok (binder, source)) :
    ∃ key tail, header = key :: tail ∧ binderToken key = binder ∧ SourceShape ctx tail source := by
  cases header with
  | nil => contradiction
  | cons a xs =>
    obtain ⟨v,parsed,eq⟩ := Core.Result.bind_ok run
    cases eq
    exact ⟨_,_,rfl,rfl,remaining_shape parsed⟩

structure RangeSite where
  header : Phrase
  parser : SyntaxContext
  source : Sequence
  count : Surface.Frame.CountLoop
  parses : rangeHead parser header = .ok (count.binder, source)

end Vive.Compiler.Correspondence.Framed

