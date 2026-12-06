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

/-- A missing name selects every direct field of the written place. -/
structure PlaceBinding where
  target : Token
  path : String
  alias? : Option Token

def PlaceBinding.parse : Parse PlaceBinding := do
  let all ← Surface.accept ".."
  let first ← parseName
  let explicit := !all && (← Surface.accept "=")
  let target ← if explicit then parseName else pure first
  let mut last := target
  let mut path := target.text
  while ← Surface.accept "." do
    last ← parseName
    path := path ++ "." ++ last.text
  unless all || explicit || path.contains '.' do Surface.syntaxError target "expected a record field"
  return ⟨target,path,if all then none else some (if explicit then first else last)⟩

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
  | scope | fields (source : Expr) | fill (value : Expr)

def operandRange? : Expr → Option OperandRange
  | .name t => if t.text == ".." then some .scope else none
  | .field e t => if t.text == ".." then some (.fields e) else none
  | e@(.unary t value) =>
    if t.text == ".." then some (.fill (if value matches .literal _ 0 then e else value)) else none
  | _ => none

def namedArgument? : Expr → Option (Token × Expr)
  | .binary colon (.name key) value => if colon.text == ":" then some (key, value) else none
  | _ => none

def rangeArgument (e : Expr) := (operandRange? e).isSome || (namedArgument? e).isSome

/-- Look up an opened member in value positions after parsing at the
    current lexical scope. A selector, argument label or reflection
    key retains its name even if an opened family uses that spelling. -/
private partial def resolveSymbols (symbols : ValueNames) (e : Expr) (value := true) : Parse Expr := do
  match e with
  | .name t =>
    if !value || (← get).hasPlace t.text then return e
    match symbols.find? t.text with
    | .ok none => return e
    | .ok (some n) =>
      modify fun c => {c with usedMembers := c.usedMembers.insert t.text t}
      return .literal {t with text := toString n} n
    | .error msg => syntaxError t msg
  | .unary t a => return .unary t (← resolveSymbols symbols a (!["move","edit","&"].contains t.text))
  | .binary t a b => return .binary t (← resolveSymbols symbols a (t.text != ":")) (← resolveSymbols symbols b)
  | .call t args =>
    let reflection := symbols.reflects t.text
    let args ← args.mapIdxM fun i a => resolveSymbols symbols a (!reflection || (i > 0 && t.text == "nameof"))
    return .call t args
  | .field base f => return .field (← resolveSymbols symbols base false) f
  | .index base at_ i => return .index (← resolveSymbols symbols base false) at_ (← resolveSymbols symbols i)
  | .window base at_ pos n =>
    return .window (← resolveSymbols symbols base false) at_ (← resolveSymbols symbols pos) (← resolveSymbols symbols n)
  | .propagate t a => return .propagate t (← resolveSymbols symbols a)
  | _ => return e

def scopedValue (parser : Parse Expr) : Parse Expr := do
  let e ← parser
  if let some symbols := (← get).values? then resolveSymbols symbols e else pure e

def valueExpression (minimum : Nat := 1) : Parse Expr :=
  scopedValue (Surface.expression minimum)

def resultOperand : Parse Expr := do
  if (← Surface.peek).text != ".." || (← Surface.peekAt 1).text == "0" then
    return ← valueExpression
  let e ← Surface.Parser.argument true
  if operandRange? e matches some .scope then
    Surface.syntaxError (e.site.token "..") "expected a scalar literal or source place after '..'"
  return e

/-- At the declared width, each typed zero already occupies one place. -/
def resultRange? (es : List Expr) (width : Nat) : Option (String → Expr) :=
  if es.length == width && es.all (fun e => !rangeArgument e || (e matches .unary _ (.literal _ 0))) then none
  else es.findSome? fun e => match operandRange? e with
    | some (.fill value) => some fun _ => value
    | some (.fields source) => some fun key => .field source (e.site.token key)
    | _ => none

inductive CallOperand where
  | place (name : String)
  | window (root : String) (offset count : Expr)
  | resident (arg : Expr)
  deriving Inhabited

def parseCallOperand (operand : List String → Parse String := parseWord) : Parse CallOperand := do
  let start ← Surface.peek
  let root ← operand ["[",",",")"]
  unless ← Surface.accept "[" do return .place root
  if let some dots ← Parser.windowPrefix? true then
    let count ← if (← Surface.peek).text == "]" then
        pure (Expr.field (.name (start.toSite.token root)) (dots.toSite.token "len"))
      else Surface.expression
    Surface.expect "]"
    return .window root (.literal dots 0) count
  let offset ← Surface.expression
  if ← Surface.accept "]" then
    let parts := root.splitOn "."
    let base := parts.tail.foldl (fun e n => Expr.field e (start.toSite.token n))
      (.name (start.toSite.token parts.head!))
    return .resident (← Parser.postfix true (.index base start.toSite offset))
  Surface.expect ","
  let count ← Surface.expression
  Surface.expect "]"
  return .window root offset count

/-- A whole frame can omit its modes. Keep an explicit mode separate
    from the operand until the receiving signature is known. -/
def parseMarkedOperand (operand : List String → Parse String := parseWord) : Parse (Option Token × CallOperand) := do
  let head ← Surface.peek
  let next ← Surface.peekAt 1
  let mode ← if ["edit","move","take"].contains head.text && placeName next.text then
    some <$> Surface.take
  else pure none
  return (mode, ← parseCallOperand operand)

abbrev readCallOperands (operand : List String → Parse String) :=
  parseOperands (fun name => (none, CallOperand.place name)) (parseMarkedOperand operand)

def parseCallOperands := readCallOperands parseWord

end Vive.Surface.Frame
