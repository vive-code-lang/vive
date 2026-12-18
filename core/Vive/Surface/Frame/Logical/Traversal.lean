-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands
import Vive.Surface.Frame.Logical.Parameters
import Vive.Surface.Frame.Logical.Calls

/-! Parse the inputs of one traversal. The following word may introduce
    a predicate after the binders, sources and bounds are complete. -/
namespace Vive.Surface.Frame.Logical
open Parser (manyWhile)

inductive ItemMode where
  | fresh | assign | place
  deriving BEq, Inhabited

structure ItemBinder where
  item : Token
  fields : List PlaceBinding := []
  mode : ItemMode := .fresh

def itemBinder : Parse ItemBinder := do
  let next := (← Surface.peekAt 1).text
  let mode ← if next == "in" || next == "(" then pure ItemMode.fresh
    else if ← acceptKeyword "set" then pure .assign
    else if ← acceptKeyword "place" then pure .place
    else pure .fresh
  let opening ← Surface.peekAt 1
  if let some (item,fields) ← openingBefore? none then
    requireLexical opening
    return {item,fields,mode}
  return {item := ← parseName, mode}

/-- Each mode belongs to the item that follows it. -/
def traversalItems : Parse (ItemBinder × Array ItemBinder) := do
  let first ← itemBinder
  return (first,← manyWhile (·.text != "in") itemBinder)

private def collectionOperand (names : Std.HashSet String) : Parse Expr := do
  let marker ← Surface.peek
  let marked ← if ← acceptKeyword "&" then pure true else acceptKeyword "edit"
  let root ← parseName
  if names.contains root.text then
    Surface.syntaxError root "traversal needs distinct item and collection names"
  let source ← Surface.Parser.postfix (.name root)
  return if marked then .unary marker source else source

private def rangeMark (t : Token) := t.text == ".." || t.text == "..="

/-- A plural traversal pairs its item names with named collection paths
    in order. Each item's name is distinct from every collection root. -/
def traversalSources (first : ItemBinder) (rest : Array ItemBinder) :
    Parse (Expr × Array (ItemBinder × Expr)) := do
  let mut names := ({} : Std.HashSet String).insert first.item.text
  for item in rest do
    if names.contains item.item.text then Surface.syntaxError item.item "duplicate traversal item"
    names := names.insert item.item.text
  let source ← collectionOperand names
  let mut more := #[]
  for item in rest do
    more := more.push (item,← collectionOperand names)
  let end_ ← Surface.peek
  if rangeMark end_ then Surface.syntaxError end_ "numeric range needs a single binder"
  return (source,more)

inductive TraversalExtent where
  | whole
  | count -- the source gives the number of visits, with no item to bind
  | interval (stop : Expr) (inclusive : Bool) -- the source is the lower endpoint
  | over (first stop : Expr) (inclusive : Bool)

def TraversalExtent.bounds? : TraversalExtent → Option (Expr × Expr)
  | .over first stop _ => some (first,stop)
  | _ => none

def TraversalExtent.inclusive : TraversalExtent → Bool
  | .whole | .count => false
  | .interval _ yes | .over _ _ yes => yes

structure TraversalHead where
  ordinal : Option Token
  first : ItemBinder
  source : Expr
  companions : Array (ItemBinder × Expr)
  extent : TraversalExtent

def TraversalHead.index (h : TraversalHead) := h.ordinal.getD h.first.item

def TraversalHead.binders (h : TraversalHead) :=
  h.first :: h.companions.toList.map Prod.fst

def TraversalHead.fields (h : TraversalHead) := h.binders.flatMap (·.fields)

private def lower (site : Site) : Parse Expr := do
  if rangeMark (← Surface.peek) then return .literalAt site 0
  valueExpression

def traversalHead : Parse TraversalHead := do
  let marker ← Surface.peek
  if ← acceptKeyword "repeat" then
    return ⟨none, {item := marker}, ← valueExpression, #[], .count⟩
  expectKeyword "for"
  let ordinal ← if (← Surface.peekAt 1).text == "," then do
      let name ← parseName
      expectKeyword ","
      pure (some name)
    else pure none
  let (first,rest) ← traversalItems
  expectKeyword "in"
  let (source,companions) ← if rest.isEmpty then do pure (← lower (← Surface.peek).toSite,#[])
    else traversalSources first rest
  let over ← acceptKeyword "over"
  let extent ← if over || rangeMark (← Surface.peek) then do
      if !over && ordinal.isSome then Surface.syntaxError first.item "numeric range needs a single binder"
      let start ← if over then lower source.site else pure source
      let inclusive ← acceptKeyword "..="
      unless inclusive do expectKeyword ".."
      let stop ← valueExpression
      pure (if over then TraversalExtent.over start stop inclusive else .interval stop inclusive)
    else pure TraversalExtent.whole
  return {ordinal,first,source,companions,extent}

/-- Locate the tested operation after expanding template names. The word
    introducing the filter may itself be an input or endpoint. -/
def filterTest? (line : Array Token) : Option Nat := do
  guard (line[0]!.text == "for" && line.any (·.text == "try"))
  let tokens := line.push (line.back!.toSite.token "<eof>")
  let .ok _ rest := traversalHead {path := "",tokens} | none
  guard (line[rest.pos]?.any (·.text == "where"))
  let i := rest.pos + 1
  let marker := if line[i]?.any (·.text == "!") then i+1 else i
  guard (line[marker]?.any (·.text == "try"))
  return marker

def callMarker? (line : Array Token) (kind : Layout.RowKind) :=
  if kind == .arm then Layout.Line.arrow line kind else filterTest? line

/-- After static expansion, the operation following a filter or a
    statement arm has the same operand syntax as a whole statement. -/
def placeInlineCall (line : Array Token) (kind : Layout.RowKind) : Array Token :=
  match callMarker? line kind with
  | none => line
  | some marker =>
    let operation := (line.extract (marker+1) line.size).push (line.back!.toSite.token "<eof>")
    line.extract 0 (marker+1) ++ (placeCalls operation).pop

end Vive.Surface.Frame.Logical
