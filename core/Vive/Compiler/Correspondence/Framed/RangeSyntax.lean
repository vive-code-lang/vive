-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Phrases
import Vive.Compiler.Correspondence.Commands

/-! The binder, interval endpoints, view or table row are read from a
    single lexical header. Its traversal site keeps the parse witness. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Token Parse)

structure CollectionRange where
  source : Expr
  bounds : Option (Expr × Expr)

inductive Sequence where
  | range (first stop : Expr)
  | collection (item : Option Token) (src : CollectionRange)
  | table (name : String) (index : Expr)

private def lower : Parse Expr := do
  let first ← Surface.peek
  if first.text == ".." then return .literalAt first.toSite 0
  Surface.Frame.valueExpression

private def interval? : Parse (Option (Expr × Expr)) := do
  unless ← Surface.accept "over" do return none
  let first ← lower
  Surface.expect ".."
  return some (first, ← Surface.Frame.valueExpression)

def CollectionRange.parse : Parse CollectionRange := do
  return ⟨← Surface.Frame.valueExpression, ← interval?⟩

def Sequence.parse : Parse Sequence := do
  let source ← lower
  if ← Surface.accept ".." then return .range source (← Surface.Frame.valueExpression)
  let bounds ← interval?
  if let .index (.field (.name t) f) _ row := source then
    if bounds.isNone && f.text == "rows" then return .table t.text row
  return .collection none ⟨source, bounds⟩

def binderToken (p : Part) : Token := {p.val with text := Surface.Frame.symbolText p.val}

private def remaining (ctx : SyntaxContext) (after_ : Phrase) : Core.Result Sequence :=
  match after_ with
  | marker :: tail =>
    if marker.val.text = "in" then Phrase.read ctx tail Sequence.parse else
    match tail with
    | item :: key :: rest =>
      if marker.val.text = "," ∧ key.val.text = "in" then do
        return .collection (some (binderToken item)) (← Phrase.read ctx rest CollectionRange.parse)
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
      (read_ : Phrase.read ctx tail CollectionRange.parse = .ok source) :
      SourceShape ctx (comma::item::marker::tail) (.collection (some (binderToken item)) source)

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

