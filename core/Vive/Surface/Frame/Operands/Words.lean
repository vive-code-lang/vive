-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Private
import Vive.Surface.Syntax.Cursor

/-! Read names, compound operands and groups from a framed declaration. -/
namespace Vive.Surface.Frame

@[inline] def symbolText (t : Token) := t.unquoted.text

/-- Template expansion can generate private names in a body.
    Public labels and signature roles use source names. -/
def bindingName (local_ : Bool) : Parse Token := do
  let t ← Surface.take
  if booleanWord t.text then
    Surface.syntaxError t s!"{t.text} is a Boolean literal. Quote the place name with backticks."
  let label := if local_ then t.placeKey else t.operandName
  let name := label.unquoted
  unless Identifier.valid name.text (allowHyphen := true) || (local_ && privateName label.text) do
    Surface.syntaxError t "expected a place name or label"
  return name

abbrev parseName := bindingName true

open scoped Vive.Surface.Pass.Recursion in
/-- Collect one compound operand. Commas inside type arguments and windows
    belong to that operand. The lexer can produce >> for two closing angles. -/
@[specialize] def foldWord (stops : List String) (initial : α) (push : α → Token → α)
    (finish : Token → α → Parse β) : Parse β := do
  let start ← Surface.peek
  let mut parts := initial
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
    parts := push parts t
  if let expected :: _ := closers then Surface.syntaxError (← Surface.peek) s!"expected {expected}"
  finish start parts

/-- A compound operand can start with a place or end with a loan origin.
    A fragment spelling exactly `@` starts the origin. -/
structure OperandText where
  text : String := ""
  isEmpty : Bool := true
  origin : Bool := false

@[inline] def OperandText.push (spelling : OperandText → Token → String) (p : OperandText)
    (t : Token) : OperandText :=
  let part := spelling p t
  -- Read the flag before appending so Lean can reuse the string.
  let origin := p.origin || part == "@"
  ⟨p.text ++ part,false,origin⟩

@[inline] def collectWord (stops : List String) (spelling : OperandText → Token → String) : Parse String :=
  foldWord stops {} (OperandText.push spelling) fun start word => do
    if word.isEmpty then Surface.syntaxError start "expected an operand"
    return word.text

def parseWord (stops : List String) := collectWord stops (fun _ => symbolText)

/-- Look ahead for a nonempty operand without constructing its spelling. -/
def skipWord (stops : List String) : Parse Bool :=
  foldWord stops false (fun _ _ => true) (fun _ => pure)

/-- Each identifier and integer in a type or policy must be a whole token. -/
@[inline] def typeOperand (reader : Parse String) : Parse String := do
  let first := (← get).pos
  let word ← reader
  let c ← get
  Parser.checkTypeWords c.tokens first c.pos
  return word

/-- Keep quoted names whole, including parameters inside a worker header. -/
def namedWord (stops : List String) : Parse String := do
  let start ← get
  let word ← typeOperand (parseWord stops)
  match Parser.typeHyphen? start (← get).pos word with
  | none => return word
  | some t => Surface.syntaxError t "quote each hyphenated name with backticks"

/-- Read a type or operation name. A loan origin after `@` still
    selects the physical input, even in an otherwise nominal type. -/
def declaredWord (stops : List String) := typeOperand <| collectWord stops fun parts t =>
  match t.role with
  | .groupInput path => if parts.origin then t.text else path
  | .spelling _ | .composed _ | .privateWord .. => symbolText (if parts.origin then t.placeKey else t.operandName)
  | _ => symbolText t

/-- Bind types before joining tokens can erase the provider of an argument. -/
def boundWord (start : Cursor) (stop : Nat) (raw : String) (callee := false) : SyntaxResult String := do
  if callee && !raw.contains '<' then return raw
  if let some t := Parser.typeHyphen? start stop raw then throw (Parser.hyphenIssue t)
  if start.typeName?.isNone && !start.tokens.any (fun t => t.role matches .signatureType _) start.pos stop then return raw
  let resolve := start.typeName?.getD {name? := fun _ name => some name}
  let tokens := (start.tokens.extract start.pos stop).toList
  if !callee then return ← bindTypeNames resolve tokens
  let args := tokens.dropWhile fun t => !t.operandName.text.contains '<'
  let owner :: _ := args | return raw
  if owner.text != "<" then return ← capturedName resolve owner raw
  return raw.takeWhile (· != '<') ++ (← bindTypeNames resolve args)

def typeWord (stops : List String) (callee := false) : Parse String := do
  let start ← get
  let raw ← declaredWord stops
  typeSpelling (boundWord start (← get).pos raw callee)

/-- Locate the initializer of a typed local before expanding a fragment
    or reading a procedure body. A line ending in a colon is a label. -/
def Logical.typedInitializer? (ts : Array Token) (name : Nat) : Option Nat := do
  let colon ← ts[name+1]?
  guard (colon.text == ":" && (← ts[name+2]?).line == colon.line)
  let .ok true c := skipWord [":=",",","=",":",";","<indent>","<dedent>"] {path := "", tokens := ts, pos := name+2}
    | none
  guard ((← ts[c.pos]?).text == ":=")
  return c.pos

/-- A single captured host value can have a written type. A comma after
    `view` keeps it a separate destination. -/
def Logical.viewInitializer? (ts : Array Token) (start : Nat) : Option Nat := do
  guard ((← ts[start]?).text == "view" && placeWord (← ts[start+1]?).text)
  if (← ts[start+2]?).text == ":=" then return start+2
  typedInitializer? ts (start+1)

/-- Core supplies the names in declaration order. Keep the site supplying
    each one, including the implicit Self of an interface. -/
def parameterSites (tokens : Array Token) (params : List String) : List (String × Site) := Id.run do
  if params.isEmpty then return []
  let kind := tokens[if tokens[0]!.text == "pub" then 1 else 0]!
  let mut sites := if kind.text == "interface" || kind.text == "dynamic" then [kind.toSite] else []
  for i in [:tokens.size] do
    match tokens[i]!.text with
    | "<" | "," => sites := tokens[i+1]!.toSite :: sites
    | ">" | "(" | "<line>" => break
    | _ => pure ()
  return params.zip sites.reverse

/-- The placement hint follows the procedure name. The name itself may be
    `cold`, including when it introduces type parameters. -/
def procedureName : Parse (String × Bool) := do
  let word := namedWord ["cold","("]
  let n ← if ← Surface.accept "cold" then do
    let generic ← if (← Surface.peek).text == "<" then word else pure ""
    pure ("cold" ++ generic)
    else word
  return (n,← Surface.acceptKeyword "cold")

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

end Vive.Surface.Frame
