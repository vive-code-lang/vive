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
  if let some (item,fields) ← openingBefore? none then return {item,fields}
  if (← Surface.peekAt 1).text != "in" then
    if ← Surface.accept "set" then return {item := ← parseName, mode := .assign}
    if ← Surface.accept "place" then
      if let some (item,fields) ← openingBefore? none then return {item,fields,mode := .place}
      return {item := ← parseName, mode := .place}
  return {item := ← parseName}

/-- An item mode introduces a group, like a mode in a parameter list. -/
def traversalItems : Parse (ItemBinder × Array ItemBinder) := do
  let first ← itemBinder
  if (← Surface.peek).text == "in" then return (first,#[])
  let items ← manyWhile (·.text != "in") itemBinder
  let mut mode := first.mode
  let mut rest := #[]
  for item in items do
    if item.mode != .fresh then mode := item.mode
    rest := rest.push {item with mode}
  return (first,rest)

private def collectionOperand (names : Std.HashSet String) : Parse Expr := do
  let marker ← Surface.peek
  let loan ← Surface.accept "&"
  let root ← parseName
  if names.contains root.text then
    Surface.syntaxError root "traversal needs distinct item and collection names"
  let source := (← directFields).foldl Expr.field (.name root)
  return if loan then .unary marker source else source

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
  if end_.text == ".." then Surface.syntaxError end_ "numeric range needs a single binder"
  return (source,more)

inductive TraversalExtent where
  | whole
  | interval (stop : Expr) -- the source is the lower endpoint
  | over (first stop : Expr)

def TraversalExtent.bounds? : TraversalExtent → Option (Expr × Expr)
  | .over first stop => some (first,stop)
  | _ => none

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
  if (← Surface.peek).text == ".." then return .literalAt site 0
  valueExpression

def traversalHead (logical : Bool) : Parse TraversalHead := do
  let ordinal ← if (← Surface.peekAt 1).text == "," then do
      let name ← parseName
      Surface.expect ","
      pure (some name)
    else pure none
  let (first,rest) ← if logical then traversalItems
    else pure (({item := ← parseName} : ItemBinder),#[])
  Surface.expect "in"
  let (source,companions) ← if rest.isEmpty then do pure (← lower (← Surface.peek).toSite,#[])
    else traversalSources first rest
  let extent ← if ← Surface.accept "over" then do
      let start ← lower source.site
      Surface.expect ".."
      pure (TraversalExtent.over start (← valueExpression))
    else do
      if ← Surface.accept ".." then
        if ordinal.isSome then Surface.syntaxError first.item "numeric range needs a single binder"
        pure (TraversalExtent.interval (← valueExpression))
      else pure TraversalExtent.whole
  return {ordinal,first,source,companions,extent}

/-- Locate the tested operation after expanding template names. The word
    introducing the filter may itself be an input or endpoint. -/
def filterTest? (line : Array Token) : Option Nat := do
  guard (line[0]!.text == "for" && line.any (·.text == "try"))
  let tokens := line.push (line.back!.toSite.token "<eof>")
  let .ok _ rest := traversalHead true {path := "",tokens,pos := 1,logicalFrame := true} | none
  guard (line[rest.pos]?.any (·.text == "where"))
  let i := rest.pos + 1
  let marker := if line[i]?.any (·.text == "!") then i+1 else i
  guard (line[marker]?.any (·.text == "try"))
  return marker

def placeFilterCall (line : Array Token) : Array Token :=
  match filterTest? line with
  | none => line
  | some marker =>
    let operation := (line.extract (marker+1) line.size).push (line.back!.toSite.token "<eof>")
    line.extract 0 (marker+1) ++ (placeCalls operation).pop

end Vive.Surface.Frame.Logical
