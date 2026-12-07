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
  fields : List Surface.Frame.PlaceBinding := []
  mode : Surface.Frame.Logical.ItemMode := .fresh
  companions : Array (Surface.Frame.Logical.ItemBinder × Expr) := #[]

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
  return {source := ← Surface.Frame.valueExpression, bounds := ← interval?}

def Sequence.parse : Parse Sequence := do
  let source ← lower
  if ← Surface.accept ".." then return .range source (← Surface.Frame.valueExpression)
  let bounds ← interval?
  if let .index (.field (.name t) f) _ row := source then
    if bounds.isNone && f.text == "rows" then return .table t.text row
  return .collection none {source,bounds}

def binderToken (p : Part) : Token := {p.val with text := Surface.Frame.symbolText p.val}

def CollectionRange.binding : Parse (Token × CollectionRange) := do
  let (first,rest) ← Surface.Frame.Logical.traversalItems
  Surface.expect "in"
  if rest.isEmpty then return (first.item,{(← CollectionRange.parse) with fields:=first.fields,mode:=first.mode})
  let (source,companions) ← Surface.Frame.Logical.traversalSources first rest
  return (first.item,{source,companions,fields:=first.fields,mode:=first.mode,bounds := ← interval?})

def rangeHead (ctx : SyntaxContext) (header : Phrase) : Core.Result (Token × Sequence) := do
  let key :: marker :: tail := header | throw "expected a traversal header"
  if marker.val.text = "in" ∧ key.val.text ≠ ".." then
    return (binderToken key, ← Phrase.read ctx tail Sequence.parse)
  else if marker.val.text = "," then
    let (item,src) ← Phrase.read ctx tail CollectionRange.binding
    return (binderToken key, .collection (some item) src)
  else
    let (item,src) ← Phrase.read ctx header CollectionRange.binding
    return (item,.collection none src)

inductive SourceShape (ctx : SyntaxContext) : Phrase → Token → Sequence → Prop
  | single (hi : marker.val.text = "in") (read_ : Phrase.read ctx tail Sequence.parse = .ok source) :
      SourceShape ctx (key::marker::tail) (binderToken key) source
  | indexed (sep : comma.val.text = ",")
      (read_ : Phrase.read ctx tail CollectionRange.binding = .ok (item,source)) :
      SourceShape ctx (key::comma::tail) (binderToken key) (.collection (some item) source)
  | item (read_ : Phrase.read ctx header CollectionRange.binding = .ok (item,source)) :
      SourceShape ctx header item (.collection none source)

theorem rangeHead_written (run : rangeHead ctx header = .ok (binder, source)) :
    SourceShape ctx header binder source := by
  unfold rangeHead at run
  split at run
  · split at run
    · rename_i valid
      obtain ⟨_,parsed,eq⟩ := Core.Result.bind_ok run
      cases eq
      exact .single valid.1 parsed
    · split at run
      · obtain ⟨⟨_,_⟩,parsed,eq⟩ := Core.Result.bind_ok run
        cases eq
        exact .indexed (by assumption) parsed
      · obtain ⟨⟨_,_⟩,parsed,eq⟩ := Core.Result.bind_ok run
        cases eq
        exact .item parsed
  · contradiction

structure RangeSite where
  header : Phrase
  parser : SyntaxContext
  source : Sequence
  count : Surface.Frame.CountLoop
  parses : rangeHead parser header = .ok (count.binder, source)

end Vive.Compiler.Correspondence.Framed

