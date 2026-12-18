-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FrameMarkers
import Vive.Surface.Frame.Codes.Data
import Vive.Surface.Frame.Operands.Argument
import Vive.Surface.Frame.Operands.Words
import Vive.Surface.Frame.Operands.Wire
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Syntax

/-! Read frame arguments and results in the current lexical scope. -/
namespace Vive.Surface.Frame

/-- Only names visible in the caller can denote its existing storage.
    A compound or quoted operand can name a slot that no token reserved. -/
def readOperand (calls : Callables) (cursor : Cursor) (hidden : String → Bool) (stops : List String) : Parse String := do
  let start ← get
  let site ← Surface.peek
  let word ←
    if site.text.front.isAlphanum && !stops.contains site.text && stops.contains (← Surface.peekAt 1).text then do
      discard Surface.take
      pure (number.decimal (symbolText site.placeKey))
    else collectWord stops fun parts t => symbolText (if parts.isEmpty then t.placeKey else t)
  let stop := (← get).pos
  if start.pos+1 < stop && (site.text == "%" || Identifier.validPath word true) then
    Parser.checkTypeWords start.tokens start.pos stop
    if start.tokens.any (·.text == "-") start.pos stop then
      syntaxError site "quote each hyphenated name in a place with backticks"
  if word == ".." || cursor.hasPlace word then return word
  if word.back == '>' then return ← typeSpelling (boundWord start stop word true)
  if site.text == "%" && !calls.bodySites.isEmpty then
    let t := start.tokens[start.pos+1]!
    if let some scope := calls.scopeAt? t.toSite then
      let some key := Source.issuedFrame? (scope.nominals[·]?) (word.drop 1) |
        syntaxError t s!"unknown frame '{word.drop 1}' in the defining file"
      return "%" ++ key
  if Core.ByteFields.isExtent word then
    let visible := cursor.hasPlace (word.takeWhile (· != '.'))
    match calls.extentAt {site with text := word} (!visible) with
    | .ok (some size) => return toString size
    | .ok none => pure ()
    | .error why => syntaxError site why
  mapArgument (fun path => do
    let root := path.takeWhile (· != '.')
    let visible := cursor.hasPlace root
    if path != root && !(visible && cursor.placeVisible {site with text := root}) then
      let spelling ← if path == word then typeSpelling (boundWord start stop path true) else pure path
      let fields := spelling.splitOn "."
      let endpoint := cursor.endpoint? {site with text := root} fields.getLast! fun () => ".".intercalate fields.dropLast
      if let some n := endpoint.bind (·.value?) then return toString n
    if !visible && hidden root then
      syntaxError site s!"no visible place '{root}'"
    return selectedPath cursor.values? path) word

abbrev valueExpression (minimum : Nat := 1) := Surface.expression minimum

/-- An arm's family binds its unqualified names. Integer operators
    tighter than `|` belong to the key. Parentheses enclose a complete
    expression, including a bitwise OR. -/
def matchKeyExpression (family : Option (String × CodeGroup)) : Parse Expr := do
  let t ← Surface.peek
  if t.text.front.isDigit then
    let next := (← Surface.peekAt 1).text
    if next == "|" || next == "=>" then
      if let some n := number.value? t.text then
        discard Surface.take
        return .literal t n
  if let some (name,group) := family then
    let key := t.operandName.unquoted.text
    if Identifier.valid key true then
      discard Surface.take
      match group.value name key with
      | .ok n => return .literal t n
      | .error why => Surface.syntaxError t why
  let e ← Surface.expression (Surface.Parser.power "|" + 1)
  let next := (← Surface.peek).text
  if next == "|" || next == "=>" then return e.constantDigits
  Surface.Parser.operators 1 e

/-- An explicit zero already has a type at its destination. Other
    ranges take their width and field names from the destination list. -/
def expandsAt (ts : Array Token) (i : Nat) : Bool :=
  ts[i]?.any (·.text == "..") && !ts[i+1]?.any (·.text == "0")

open scoped Vive.Surface.Pass.Recursion in
/-- A destination denotes a stable place. An opened name and its written
    field path go through the same resolution before any value is staged. -/
def tupleHead : Parse (Array Token × Bool) := do
  let mut names := #[]
  let spaced := placeWord (← Surface.peekAt 1).text
  let symbols := (← get).values?
  repeat
    let root ← parseName
    let mut path := root.text
    while ← Surface.accept "." do path := path ++ "." ++ (← parseName).text
    let key := if path == root.text then root else {root with text := selectedPath symbols path}
    names := names.push key
    if spaced then
      unless placeWord (← Surface.peek).text do break
    else unless ← Surface.accept "," do break
  let fresh ← Surface.accept ":="
  if fresh then
    if let some field := names.find? (·.text.contains '.') then
      Surface.syntaxError field "a field already has storage, use = to assign it"
  else Surface.expect "="
  return (names,fresh)

/-- Resolve each receiver before a match arm can shadow it. The same
    place and a whole place with its field cannot receive two results. -/
def tupleOverlap? (names : List Token) (place : String → String) : Option (Token × String) := do
  let written := names.filter (·.text != "_")
  guard (written matches _ :: _ :: _)
  let paths := written.map fun n => place n.text
  let path ← Vive.duplicate? paths <|> do
    guard (paths.any (·.contains '.'))
    let all := Std.HashSet.ofList paths
    paths.find? fun p => Source.foldPrefixes p '.' false fun i found =>
      found || all.contains (p.extract 0 i)
  let writes := names.zipIdx.filter fun (t,_) =>
    let p := place t.text
    t.text != "_" && (p == path || path.startsWith (p ++ "."))
  let (a,i) :: (b,j) :: _ := writes | none
  let display := fun (t : Token) =>
    let root := t.text.takeWhile (· != '.')
    (t.privateSpelling? root).elim t.text (· ++ t.text.drop root.length)
  return (b,s!"Tuple destinations {i+1} ('{display a}') and {j+1} ('{display b}') overlap. Use a separate local of the same type.")

def resultOperand : Parse Expr := do
  let c ← get
  unless expandsAt c.tokens c.pos do return ← valueExpression
  let e ← Surface.Parser.argument
  if operandRange? e matches some .scope then
    Surface.syntaxError (e.site.token "..") "expected a scalar literal or source place after '..'"
  return e

/-- A sole return of literals can use a total result lookup when
    the wildcard has the same shape. Read either the normalized arm
    block or its independently delimited result phrase. -/
def terminalRow? (c : Cursor) : Option (List Nat) :=
  let inspect : Parse (Option (List Nat)) := do
    let wrapped ← Surface.accept "<indent>"
    unless ← Surface.accept "return" do Surface.expect "yield"
    let mut row := []
    repeat
      let .literal _ n ← resultOperand | return none
      row := n :: row
      unless ← Surface.accept "," do break
    if wrapped then
      Surface.expect ";"
      Surface.expect "<dedent>"
    else Surface.expect "<eof>"
    return some row.reverse
  match inspect c with
  | .ok value _ => value
  | .error .. => none

/-- Physical windows resolve the name of their parent as a place.
    Indexed and computed parents keep the whole expression. -/
def ordinaryWindow? (keep : Expr → Bool) : Expr → Option (Expr × Expr)
  | w@(.window _ _ a n) => if compoundOperand w || keep w then none else some (a,n)
  | _ => none

/-- A role or marker can supply a root outside the expression grammar.
    Its subscripts use the same postfix reader as an expression. -/
def parsePlaceOperand (operand : List String → Parse String) : Parse CallOperand := do
  let site := (← Surface.peek).toSite
  let src ← operand [",",")","[","=>"]
  let c ← get
  if (← Surface.peek).text == "[" then
    let parts := src.splitOn "."
    let base := parts.tail.foldl (fun e k => selectedField c.values? e (site.token k))
      (c.placeExpr (site.token parts.head!))
    let e ← Parser.postfix base
    return (ordinaryWindow? (fun _ => false) e).elim (.resident e) (fun (a,n) => .window src a n)
  let selected := (memberPath? c.values? src site).filter fun p => (fieldPath p).1 matches .index ..
  return selected.elim (.place src) CallOperand.resident

/-- Keep computations and typed selectors as written. Physical names
    and ordinary windows use the place grammar. -/
def computedOperand? (keep : Expr → Bool) : Parse (Option Expr) := do
  let first ← Surface.peek
  let fields := (← get).fieldNames
  unless (![",",")","=>"].contains (← Surface.peekAt 1).text || booleanWord first.text ||
      (!fields.isEmpty && fields.contains first.unquoted.text)) do return none
  -- Frame and grant markers always name physical operands.
  if first.text == "%" || first.text == "@" then return none
  let e ← if first.text == ".." then Parser.argument else Surface.expression
  if [",",")"].contains (← Surface.peek).text &&
      ((e matches .window ..) || compoundOperand e || (operandRange? e matches some (.fields ..)) || keep e) then return some e
  return none

def parseCallOperand (operand : List String → Parse String := parseWord)
    (keep : Expr → Bool := fun _ => false) : Parse CallOperand := fun cursor =>
  match computedOperand? keep cursor with
  | .ok (some e) next =>
    match ordinaryWindow? keep e with
    | none => .ok (.resident e) next
    | some (a,n) => match operand [",",")","[","=>"] cursor with
      | .ok src _ => .ok (.window src a n) next
      | .error why rest => .error why rest
  | _ => parsePlaceOperand operand cursor

/-- A whole frame can omit its modes. Keep an explicit mode separate
    from the operand until the receiving signature is known. -/
def parseMarkedOperand (operand : List String → Parse String := parseWord)
    (keep : Expr → Bool := fun _ => false) : Parse (Option Token × CallOperand) := do
  let c ← get
  let mode ← if ["edit","move","take"].contains c.tokenAt.text && transferOperand (c.tokenAt (c.pos+1)).text then
    some <$> Surface.take
  else pure none
  return (mode, ← parseCallOperand operand keep)

/-- The arrow belongs to the current word. Keep its success target
    separate from the input until the physical roles have been bound. -/
@[inline] def parseWriteback (mode : Option Token) (value : CallOperand) : Parse (Option Token) := do
  if ← Surface.accept "=>" then do
    let .place n := value | Surface.syntaxError (← Surface.peek) "expected a word input before '=>'"
    if mode.isSome || n == ".." || Source.hasMarker n '%' || Source.hasMarker n '@' then
      Surface.syntaxError (← Surface.peek) "expected a word input before '=>'"
    let dst ← parseName
    let path ← Surface.dottedFields Surface.Parser.memberName dst.text
    return some {dst with text := selectedPath (← get).values? path}
  else pure none

def frameActual (operand : List String → Parse String) (keep : Expr → Bool) : Parse FrameActual := do
  let cursor ← get
  let label ← if cursor.hasOperandLabel then do
      let (key,_) ← Parser.operandLabel
      pure (some key)
    else pure none
  let start ← get
  if (← Surface.peek).text == "=>" then
    Surface.syntaxError (← Surface.peek) "write input => result as one argument"
  let (mode,value) ← parseMarkedOperand operand keep
  let writeback? ← parseWriteback mode value
  return ⟨mode,value,label,start.tokens[start.pos+mode.isSome.toNat]?,writeback?⟩

abbrev readCallOperands (operand : List String → Parse String) (keep : Expr → Bool) :=
  parseOperands FrameActual.place (frameActual operand keep)

def parseCallOperands := readCallOperands parseWord (fun _ => false)

end Vive.Surface.Frame
