-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands.Words
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Syntax

/-! Read frame arguments and results in the current lexical scope. -/
namespace Vive.Surface.Frame

/-- Only the base and index/count slots of a window are local references.
    Field paths and type arguments otherwise preserve their source spelling. -/
@[specialize] def mapArgument [Monad m] (read : String → m String) (s : String) : m String := do
  if let [base,rest] := s.splitOn "[" then
    if rest.endsWith "]" then
      let indexes ← (rest.dropRight 1 |>.splitOn ",").mapM read
      return (← read base) ++ "[" ++ String.intercalate "," indexes ++ "]"
  read s

/-- Only names visible in the caller can denote its existing storage.
    A compound or quoted operand can name a slot that no token reserved. -/
def readOperand (cursor : Cursor) (hidden : String → Bool) (stops : List String) : Parse String := do
  let site ← Surface.peek
  let word ← parseWord stops
  if cursor.hasPlace word then return word
  mapArgument (fun path => do
    let root := path.takeWhile (· != '.')
    if path != root then
      let fields := path.splitOn "."
      if let some (.integer n) := cursor.endpoint? root fields.getLast! (fun () => ".".intercalate fields.dropLast) then
        return toString n
    if !cursor.hasPlace root && hidden root then
      syntaxError site s!"no visible place '{root}'"
    return selectedPath cursor.values? path) word

/-- Look up an opened member in value positions after parsing at the
    current lexical scope. A selector, argument label or reflection
    key retains its name even if an opened family uses that spelling. -/
private partial def resolveSymbols (symbols : ValueNames) (e : Expr) (value := true) : Parse Expr := do
  match e with
  | .name t =>
    if !value then return e
    return (← openedLiteral? t).getD e
  | .unary t a => return .unary t (← resolveSymbols symbols a (!["move","edit","&"].contains t.text))
  | .binary t a b => return .binary t (← resolveSymbols symbols a (t.text != ":")) (← resolveSymbols symbols b)
  | .call t args =>
    let reflection := symbols.reflects t.text
    let args ← args.mapIdxM fun i a => resolveSymbols symbols a (!reflection || (i > 0 && t.text == "nameof"))
    return .call t args
  | .field base f =>
    if let .name key := base then
      if let some e ← openedColumn? symbols key f then return e
    return selectedField symbols (← resolveSymbols symbols base false) f
  | .index owner site (.unary marker@{text := "@", ..} pos) =>
    let owner ← resolveSymbols symbols owner false
    let some base := symbols.byteAddress? owner | syntaxError marker "expected a scalar packed layout for a byte address"
    return .index base site (← resolveSymbols symbols pos)
  | .index base at_ i => return .index (← resolveSymbols symbols base false) at_ (← resolveSymbols symbols i)
  | .window base at_ pos n =>
    let parent := selectedParent symbols (← resolveSymbols symbols base false) at_ .window
    return .window parent at_ (← resolveSymbols symbols pos) (← resolveSymbols symbols n)
  | .propagate t a => return .propagate t (← resolveSymbols symbols a)
  | _ => return e

def scopedValue (parser : Parse Expr) : Parse Expr := do
  let e ← parser
  if let some symbols := (← get).values? then resolveSymbols symbols e else pure e

def valueExpression (minimum : Nat := 1) : Parse Expr :=
  scopedValue (Surface.expression minimum)

/-- An explicit zero already has a type at its destination. Other
    ranges take their width and field names from the destination list. -/
private def expandsAt (n : Nat) : Parse Bool := do
  return (← Surface.peekAt n).text == ".." && (← Surface.peekAt (n+1)).text != "0"

open scoped Vive.Surface.Pass.Recursion in
def roleAssignment (next : String) : Parse Bool := do
  if next == "," then return true
  if next == "." then
    let mut i := 1
    while (← Surface.peekAt i).text == "." do i := i+2
    return (← Surface.peekAt i).text == ","
  unless next == "=" || next == ":=" do return false
  return ← expandsAt 2

open scoped Vive.Surface.Pass.Recursion in
/-- A destination denotes a stable place. An opened name and its written
    field path go through the same resolution before any value is staged. -/
def tupleHead : Parse (Array Token × Bool) := do
  let mut names := #[]
  let spaced := placeName (← Surface.peekAt 1).text
  let symbols := (← get).values?
  repeat
    let root ← parseName
    let mut path := root.text
    while ← Surface.accept "." do path := path ++ "." ++ (← parseName).text
    let key := if path == root.text then root else {root with text := selectedPath symbols path}
    names := names.push key
    if spaced then
      unless placeName (← Surface.peek).text do break
    else unless ← Surface.accept "," do break
  let fresh ← Surface.accept ":="
  if fresh then
    if let some field := names.find? (·.text.contains '.') then
      Surface.syntaxError field "a field already has storage, use = to assign it"
  else Surface.expect "="
  return (names,fresh)

/-- A physical exit can consume a named source. At a delimiter,
    `move` by itself is still an ordinary place name. -/
def movedOutput? : Parse (Option Token) := do
  unless (← Surface.peek).text == "move" do return none
  let next ← Surface.peekAt 1
  unless next.text == "(" || placeName (symbolText next) do return none
  discard Surface.take
  let parens ← Surface.accept "("
  let src ← parseName
  if parens then Surface.expect ")"
  return some src

def resultOperand : Parse Expr := do
  unless ← expandsAt 0 do return ← valueExpression
  let e ← scopedValue (Surface.Parser.argument true)
  if operandRange? e matches some .scope then
    Surface.syntaxError (e.site.token "..") "expected a scalar literal or source place after '..'"
  if operandRange? e matches some (.fields _ true) then
    Surface.syntaxError (e.site.token "..") "a lexical fallback requires a call or constructor"
  return e

/-- A sole return of literals can use a total result lookup when
    the wildcard has the same shape. Read either the normalized arm
    block or its independently delimited result phrase. -/
def terminalRow? (c : Cursor) : Option (List Nat) :=
  let inspect : Parse (Option (List Nat)) := do
    let wrapped ← Surface.accept "{"
    discard <| Surface.accept "return"
    let mut row := []
    repeat
      let .literal _ n ← resultOperand | return none
      row := n :: row
      unless ← Surface.accept "," do break
    if wrapped then
      Surface.expect ";"
      Surface.expect "}"
    else Surface.expect "<eof>"
    return some row.reverse
  match inspect c with
  | .ok value _ => value
  | .error .. => none

def parsePlaceOperand (operand : List String → Parse String) : Parse CallOperand := do
  let start ← Surface.peek
  let root ← operand ["[",",",")"]
  unless ← Surface.accept "[" do return .place root
  let limit := fun (dots : Token) => do
    if (← Surface.peek).text == "]" then pure (.name dots) else Surface.expression
  if let some dots ← Parser.windowPrefix? true then
    let count ← limit dots
    Surface.expect "]"
    return .window root (.literal dots 0) count
  let offset ← Surface.expression
  if ← Surface.accept "]" then
    let parts := root.splitOn "."
    let base := parts.tail.foldl (fun e n => Expr.field e (start.toSite.token n))
      ((← get).placeExpr (start.toSite.token parts.head!))
    return .resident (← Parser.postfix true (.index base start.toSite offset))
  if let some dots ← Parser.windowPrefix? true then
    let stop ← limit dots
    Surface.expect "]"
    return .window root offset (.windowEnd dots stop)
  Surface.expect ","
  let count ← Surface.expression
  Surface.expect "]"
  return .window root offset count

/-- Recognize a complete expression between operand separators. Names
    and their existing selectors use the place grammar. -/
def computedOperand? : Parse (Option Expr) := do
  unless (← get).logicalFrame && ![",",")"].contains (← Surface.peekAt 1).text do return none
  let group := (← Surface.peek).text == ".." && placeName (← Surface.peekAt 1).text
  let e ← if group then Parser.argument true else Surface.expression
  if [",",")"].contains (← Surface.peek).text &&
      (compoundOperand e || (operandRange? e matches some (.fields ..))) then return some e
  return none

def parseCallOperand (operand : List String → Parse String := parseWord) : Parse CallOperand := fun cursor =>
  match computedOperand? cursor with
  | .ok (some e) next => .ok (.resident e) next
  | _ => parsePlaceOperand operand cursor

/-- A whole frame can omit its modes. Keep an explicit mode separate
    from the operand until the receiving signature is known. -/
def parseMarkedOperand (operand : List String → Parse String := parseWord) : Parse (Option Token × CallOperand) := do
  let head ← Surface.peek
  let next ← Surface.peekAt 1
  let mode ← if ["edit","move","take"].contains head.text && placeName next.text then
    some <$> Surface.take
  else pure none
  return (mode, ← parseCallOperand operand)

def frameActual (operand : List String → Parse String) : Parse FrameActual := do
  let cursor ← get
  let label ← if cursor.logicalFrame && cursor.hasOperandLabel then do
      let (key,_) ← Parser.operandLabel
      pure (some key)
    else pure none
  let (mode,value) ← parseMarkedOperand operand
  return ⟨mode,value,label⟩

abbrev readCallOperands (operand : List String → Parse String) :=
  parseOperands FrameActual.place (frameActual operand)

/-- Resolve member paths in the explicit index and window suffixes.
    Their initial place has already passed through the operand reader. -/
def scopedCallOperands (operand : List String → Parse String) : Parse (List FrameActual) := do
  let site := (← Surface.peek).toSite
  let args ← readCallOperands operand
  let some names := (← get).values? | return args
  if names.selected?.isNone then return args
  let symbols : ValueNames := {selected? := names.selected?, byteAddress? := names.byteAddress?}
  let project := fun e => resolveSymbols symbols e
  let indexed? := fun n => (memberPath? (some symbols) n site).filter (fun p => (fieldPath p).1 matches .index ..)
  args.mapM fun arg => do
    match arg.value with
    | .place n =>
      if let some owner := indexed? n then return {arg with value := .resident owner}
      return arg
    | .window n i len =>
      let offset ← project i
      let count ← project len
      let initial := (indexed? n).getD (.name (site.token n))
      let parent := selectedParent symbols initial site .window
      if (fieldPath parent).1 matches .index .. then
        return {arg with value := .resident (.window parent site offset count)}
      return {arg with value := .window n offset count}
    | .resident e => return {arg with value := .resident (← project e)}

def parseCallOperands := readCallOperands parseWord

end Vive.Surface.Frame
