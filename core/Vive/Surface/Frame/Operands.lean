-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Private
import Vive.Surface.Syntax
import Vive.Surface.Pass.Recursion

namespace Vive.Surface.Frame

/-- Backticks quote one symbol, including punctuation in an external name.
    Double quotes denote a byte literal and are retained for Core. -/
def symbolText (t : Token) : String :=
  if t.text.startsWith "`" then t.text.drop 1 |>.dropRight 1 else t.text

def parseName : Parse Token := do
  let t ← Surface.take
  let s := symbolText t
  unless Identifier.valid s (allowHyphen := true) || privateName t.text do Surface.syntaxError t "expected a place or label name"
  return {t with text := s}

open scoped Vive.Surface.Pass.Recursion in
/-- Collect one compound operand. Commas inside type arguments and windows
    belong to that operand. The lexer can produce >> for two closing angles. -/
def parseWord (stops : List String) : Parse String := do
  let start ← Surface.peek
  let mut parts := #[]
  let mut closers : List String := []
  repeat
    let t ← Surface.peek
    if (closers.isEmpty && stops.contains t.text) || t.text == "<eof>" then break
    discard Surface.take
    match t.text with
    | "(" => closers := ")" :: closers
    | "[" => closers := "]" :: closers
    | "<" => closers := ">" :: closers
    | ">>" => if closers.take 2 == [">",">"] then closers := closers.drop 2
    | ")" | "]" | ">" =>
      if closers.head? == some t.text then closers := closers.tail!
      else if t.text != ">" then Surface.syntaxError t s!"unexpected {t.text} in operand"
    | _ => pure ()
    parts := parts.push (symbolText t)
  if let expected :: _ := closers then Surface.syntaxError (← Surface.peek) s!"expected {expected}"
  if parts.isEmpty then Surface.syntaxError start "expected an operand"
  return String.join parts.toList

/-- The placement hint follows the procedure name. The name itself may be
    `cold`, including when it introduces type parameters. -/
def procedureName : Parse (String × Bool) := do
  let n ← if ← Surface.accept "cold" then do
    let generic ← if (← Surface.peek).text == "<" then parseWord ["cold","("] else pure ""
    pure ("cold" ++ generic)
    else parseWord ["cold","("]
  return (n,← Surface.accept "cold")

open scoped Vive.Surface.Pass.Recursion in
/-- Parenthesized comma-separated operation operands. A group is one nested
    operand sequence in the underlying operation grammar. -/
def parseOperands [Inhabited α] (symbol : String → α) (arg : Parse α) : Parse (List α) := do
  Surface.expect "("
  let mut args := #[]
  if ← Surface.accept ")" then return []
  repeat
    if (← Surface.peek).text == "group" && (← Surface.peekAt 1).text == "(" then
      discard Surface.take
      args := args.push (symbol "(") ++ (← parseOperands symbol arg).toArray |>.push (symbol ")")
    else
      args := args.push (← arg)
    if ← Surface.accept ")" then break
    Surface.expect ","
  return args.toList
partial_fixpoint

def parseArguments := parseOperands id (parseWord [",",")"])

/-- Bare and projected ranges select places. A literal supplies a
    value at each position, preserving the typed zero initializer. -/
inductive OperandRange where
  | scope | fields (source : Expr) (fallback : Bool) | fill (value : Expr)

def operandRange? (arg : Expr) : Option OperandRange := match arg with
  | .name t => if t.text == ".." then some .scope else none
  | .field e t => if t.text == ".." then some (.fields e false) else none
  | .binary {text := "..", ..} source (.name {text := "..", ..}) => some (.fields source true)
  | e@(.unary t value) =>
    if t.text == ".." then some (.fill (if value matches .literal _ 0 then e else value)) else none
  | _ => none

def namedArgument? : Expr → Option (Token × Expr)
  | .binary colon (.name key) value => if colon.text == ":" then some (key, value) else none
  | _ => none

def rangeArgument (e : Expr) := (operandRange? e).isSome || (namedArgument? e).isSome

def fieldPath (e : Expr) : Expr × List String := collect e []
where
  collect : Expr → List String → Expr × List String
    | .field base field, fields => collect base (field.text :: fields)
    | base, fields => (base,fields)

def residentRoot : Expr → Expr
  | .window root .. => root
  | arg => arg

private def sameSelector : Expr → Expr → Bool
  | .name x, .name y => x.text == y.text
  | .literal _ x, .literal _ y => x == y
  | .field a x, .field b y => x.text == y.text && sameSelector a b
  | .index a _ x, .index b _ y =>
    (x matches .name .. | .literal ..) && sameSelector x y && sameSelector a b
  | _, _ => false

/-- Only windows at the same named or literal subscripts can share
    the resident selected by an edited window. -/
def siblingWindows : Expr → Expr → Bool
  | .window root .., .window other .. => sameSelector (fieldPath root).1 (fieldPath other).1
  | _, _ => false

def editsWindow (arg : Expr) : Expr → Bool
  | .unary op e => op.text == "edit" && siblingWindows arg e
  | _ => false

private def firstResident : Expr → Option Expr
  | e@(.index base ..) => (firstResident base).orElse fun _ => some e
  | .field base .. | .window base .. => firstResident base
  | _ => none

/-- Select a shared field through the same editor that lends a sibling field.
    Lowering the shared argument first would borrow the whole parent store. -/
def sharesResident (arg other : Expr) (byRef : Bool) : Bool :=
  if !byRef then siblingWindows arg other else
    match firstResident arg, firstResident other with
    | some a, some b => sameSelector a b
    | _, _ => false

def editsResident (arg : Expr) (byRef : Bool) : Expr → Bool
  | .unary op e => op.text == "edit" && sharesResident arg e byRef
  | _ => false

private def selectedParent (symbols : ValueNames) (base : Expr) (site : Site) (access : MemberAccess) : Expr :=
  match symbols.selected?.bind (· base access) with
  | some (.child child) => .field base (site.token child)
  | some .payload => .index base site (.literalAt site 0)
  | none => base

def selectedField (symbols : ValueNames) (base : Expr) (field : Token) : Expr :=
  .field (selectedParent symbols base field.toSite (.field field.text)) field

def memberPath? (symbols : Option ValueNames) (path : String) (site : Site := default) : Option Expr := do
  let symbols ← symbols
  guard (symbols.selected?.isSome && path.contains '.')
  let root :: keys := path.splitOn "." | none
  return keys.foldl (fun base key => selectedField symbols base (site.token key)) (.name (site.token root))

/-- Keep ordinary named child paths as places. When a member requires a
    checked index, its operand reader stages the complete expression. -/
def selectedPath (symbols : Option ValueNames) (path : String) : String :=
  match (memberPath? symbols path).map fieldPath with
  | some (.name root,fields) => ".".intercalate (root.text :: fields)
  | _ => path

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

def listLiteral : Parse (List Expr) := do
  Surface.expect "["
  let mut items := #[]
  while !(← Surface.accept "]") do
    items := items.push (← valueExpression)
    discard <| Surface.accept ","
  return items.toList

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
  let symbols := (← get).values?
  repeat
    let root ← parseName
    let mut path := root.text
    while ← Surface.accept "." do path := path ++ "." ++ (← parseName).text
    let key := if path == root.text then root else {root with text := selectedPath symbols path}
    names := names.push key
    unless ← Surface.accept "," do break
  let fresh ← Surface.accept ":="
  if fresh then
    if let some field := names.find? (·.text.contains '.') then
      Surface.syntaxError field "a field already has storage, use = to assign it"
  else Surface.expect "="
  return (names,fresh)

def tupleRole (name : Token) : String :=
  if name.text.contains '.' then (name.text.splitOn ".").getLast! else name.text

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

/-- At the declared width, each typed zero already occupies one place. -/
def resultRange? (es : List Expr) (width : Nat) : Option (String → Expr) :=
  if es.length == width && es.all (fun e => !rangeArgument e || (e matches .unary _ (.literal _ 0))) then none
  else es.findSome? fun e => match operandRange? e with
    | some (.fill value) => some fun _ => value
    | some (.fields source false) => some fun key => .field source (e.site.token key)
    | _ => none

inductive CallOperand where
  | place (name : String)
  | window (root : String) (offset count : Expr)
  | resident (arg : Expr)
  deriving Inhabited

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

def compoundOperand (e : Expr) :=
  match (fieldPath e).1 with
  | .index _ _ (.unary {text := "@", ..} _) => true
  | .name .. | .literal .. | .index .. | .window .. => false
  | _ => true

/-- Recognize a complete expression between operand separators. Names
    and their existing selectors use the place grammar. -/
def computedOperand? : Parse (Option Expr) := do
  unless (← get).logicalFrame && ![",",")"].contains (← Surface.peekAt 1).text do return none
  let e ← Surface.expression
  if [",",")"].contains (← Surface.peek).text && compoundOperand e then return some e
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

structure FrameActual where
  mode? : Option Token
  value : CallOperand
  label? : Option Token := none
  deriving Inhabited

def FrameActual.place (name : String) : FrameActual := ⟨none,.place name,none⟩

def frameActual (operand : List String → Parse String) : Parse FrameActual := do
  let label ← if (← get).logicalFrame && (← Surface.peekAt 1).text == ":" then do
      let n ← Parser.fieldLabel
      discard Surface.take
      pure (some n)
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
