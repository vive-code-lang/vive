-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Scope
import Vive.Surface.Frame.Family.Private
import Vive.Surface.Lexer.ASCII
import Vive.Surface.Pass.Recursion

/-! The token stream and its lexical context. Reading names and literals
    does not require the recursive expression or statement grammar. -/
namespace Vive.Surface

structure Cursor where
  values? : Option ValueNames := none
  usedMembers : Std.HashMap String Token := {}
  path : String
  tokens : Array Token
  pos : Nat := 0
  recordHeads : Bool := false
  statementHeads : StatementHeads := {}
  placeNames : Std.HashSet String := {}
  collectedCalls : Option (List String) := none
  logicalFrame : Bool := false
  fieldNames : NamedPlaces := {}
  scalarEndpoint? : String → NumericMember → Option ScalarEndpoint := fun _ _ => none
  frameHeaders : Frame.HeaderScope := {}
  typeName? : Option (Site → String → String) := none
  isTable : Token → Option String → Bool := fun _ _ => false
  deriving Inhabited

def Cursor.placeExpr (c : Cursor) (t : Token) : Expr :=
  match if t.isColumn then none else c.fieldNames[t.text]? with
  | none => .name t
  | some path => path.expression t

def Cursor.hasPlace (c : Cursor) (name : String) :=
  c.placeNames.contains name

@[inline] def booleanWord (word : String) := word == "true" || word == "false"

/-- Resolve a backtick spelling only after recognizing the token's role.
    A quoted keyword can then denote a place without shadowing the keyword. -/
@[inline] def Token.unquoted (t : Token) : Token :=
  if t.text.front == '`' then {t with text := (t.text.drop 1).dropRight 1} else t

/-- Field labels and vacant arguments can be place names before any
    local of that name exists. -/
@[inline] def Cursor.acceptsName (c : Cursor) (name : String) :=
  (if c.logicalFrame then Identifier.valid name || name.front == '`' else validName name) || c.hasPlace name

/-- A place shadows a type in a dotted expression. -/
@[inline] def Cursor.endpoint? (c : Cursor) (root field : String) (typeName : Unit → String) : Option ScalarEndpoint :=
  if !c.logicalFrame then none else
    (NumericMember.named? field).bind fun member =>
      if c.hasPlace root then none else c.scalarEndpoint? (typeName ()) member

open scoped Pass.Recursion

abbrev Parse := Pass Cursor

@[inline] def peekAt (n : Nat := 0) : Parse Token := do
  let c ← get
  return (c.tokens[c.pos+n]?).getD c.tokens.back!

@[inline] def peek : Parse Token := do
  let c ← get
  if h : c.pos < c.tokens.size then return c.tokens[c.pos] else return c.tokens.back!
@[inline] def take : Parse Token := do let t ← peek; modify fun s => {s with pos := s.pos+1}; return t
@[inline] def accept (spelling : String) : Parse Bool := do
  if (← peek).text != spelling then return false
  modify fun c => {c with pos := c.pos+1}; return true

def parseError (t : Token) (code msg : String) : Parse α := do
  liftM <| failAt (← get).path t.toSite code msg

def syntaxError (t : Token) (msg : String) : Parse α := parseError t "S_SYNTAX" msg

def expect (spelling : String) : Parse Unit := do
  unless ← accept spelling do syntaxError (← peek) s!"expected {spelling}, found {(← peek).text}"

/-- A typed private place retains its hidden symbol in a declaration.
    A label describes the callee and uses the fragment's original name. -/
def Token.operandName (t : Token) : Token :=
  match t.role with
  | .spelling key => if Identifier.privateName t.text then {t with text := key,role := .ordinary} else t
  | _ => t

@[inline] def Parser.fieldLabel (spelling : Token → Token := id) : Parse Token := do
  let label := spelling (← take)
  unless Identifier.valid label.text do syntaxError label "expected a field name"
  return label

def identifier : Parse Token := do
  let t ← take
  unless (← get).acceptsName t.text do
    syntaxError t s!"expected an identifier, found '{t.text}'"
  return t

/-- Read the maximal dotted suffix of a previously accepted name. -/
@[inline] def dottedFields (read : Parse Token) (root : String) : Parse String := do
  let mut name := root
  while ← accept "." do name := name ++ "." ++ (← read).text
  return name

def referenceFields (root : String) := dottedFields identifier root

/-- A qualified argument label is a path ending in a colon. Stop at
    the first token that cannot continue the path without consuming it. -/
def operandLabelAt (ts : Array Token) (pos : Nat) : Bool := Id.run do
  for i in [pos+1:ts.size:2] do
    match ts[i]!.text with
    | "." => continue
    | ":" => return !ts[i+1]?.any (·.text == ":")
    | _ => return false
  return false

def Cursor.hasOperandLabel (s : Cursor) := operandLabelAt s.tokens s.pos

def Parser.operandLabel : Parse (Token × Token) := do
  let root ← fieldLabel Token.operandName
  let key ← dottedFields fieldLabel root.text
  let colon ← peek
  expect ":"
  return ({root with text := key},colon)

def reference : Parse Token := do
  let start ← identifier
  return {start with text := ← referenceFields start.text}

def typeRef : Parse TypeRef := do
  if (← peek).text == "host" && validName (← peekAt 1).text then
    discard take
    let n ← reference
    if ["[","<"].contains (← peek).text then parseError (← peek) "S_UNSUPPORTED" "host types require a monomorphic reference"
    return .host n
  let n ← reference
  unless ← accept "[" do return .named n
  if n.text != "Result" then parseError (← peek) "S_UNSUPPORTED" "only scalar Result contracts are supported"
  let ok ← reference
  if (← peek).text == "[" then parseError (← peek) "S_UNSUPPORTED" "nested Result payloads are not supported"
  expect ","
  let err ← reference
  if (← peek).text == "[" then parseError (← peek) "S_UNSUPPORTED" "nested Result payloads are not supported"
  expect "]"
  return .result ok err

def Parser.power (s : String) : Nat :=
  if s == "<<%" || s == ">>%" then 9 else if s.utf8ByteSize > 2 then 0 else
  match s.front with
  | '|' => if s == "||" then 1 else 6
  | '&' => if s == "&&" then 2 else 8
  | '=' | '!' => if s == "==" || s == "!=" then 4 else 0
  | '<' | '>' => if s == "<<" || s == ">>" then 9 else 4
  | '^' => 7
  | '+' | '-' => if s == "->" then 0 else 10
  | '*' | '/' | '%' => 11
  | _ => 0

def number (t : Token) : Parse Nat := do
  let raw := t.text
  let some n := number.value? raw | syntaxError t "invalid numeric literal"
  return n

def Parser.signedNumber : Parse Int := do
  let neg ← accept "-"
  let n : Int := Int.ofNat (← number (← take))
  return if neg then -n else n

/-- A local or a field alias takes precedence over a code import. -/
abbrev Cursor.shadows (c : Cursor) (name : String) := c.hasPlace name || c.fieldNames.contains name

@[inline] def transferWord (name : String) := name == "edit" || name == "move"

/-- A mode before a place, quoted operand or private name is a prefix.
    A comma, selector or closing delimiter leaves the name bare. -/
@[inline] def transferOperand (word : String) :=
  let c := word.front
  c.isAlpha || c == '_' || c == '"' || c == '`' || c == '#'

@[inline] def accessPrefix (word next : String) :=
  (word == "&" && next != "(") || (transferWord word && transferOperand next)

def Cursor.openedMember? (c : Cursor) (name : String) : Except String (Option Nat) :=
  if c.shadows name then .ok none
  else if let some symbols := c.values? then symbols.find? name else .ok none

/-- Record a bare value so the finished procedure can check for
    conflicting physical storage declared later in its body. -/
private abbrev remember (t : Token) : Parse Unit :=
  modify fun c => {c with usedMembers := c.usedMembers.insert t.text t}

private abbrev imported (t : Token) (n : Nat) := Expr.literal {t with text := toString n} n

def openedLiteral? (t : Token) : Parse (Option Expr) := do
  match (← get).openedMember? t.text with
  | .ok none => return none
  | .ok (some n) =>
    remember t
    return some (imported t n)
  | .error msg => syntaxError t msg

def openedColumn? (symbols : ValueNames) (key field : Token) : Parse (Option Expr) := do
  if (← get).shadows key.text then return none
  match symbols.column? key.text field.text with
  | .ok none => return none
  | .ok (some (table,n)) =>
    remember key
    return some (.index (.name (table.token key.toSite)) field.toSite (imported key n))
  | .error msg => syntaxError key msg

def Cursor.fieldExpr (c : Cursor) (root : Token) (fields : Array Token) (after := c.pos) : Expr := Id.run do
  if !fields.isEmpty then
    let typeName := fun () => (callName root fields.pop).text
    if let some value := c.endpoint? root.text fields.back!.text typeName then
      -- A raw endpoint is already a word. Keep the bit selector
      -- on that word when a subscript follows its final field.
      if fields.back!.text == "bits" && c.tokens[after]?.any (·.text == "[") then
        return .field (value.expr root) fields.back!
      return value.expr root
    -- Keep the longest resolved endpoint (such as f32.nan.bits)
    -- before applying representation selectors in source order.
    if fields.size > 1 && (EncodingPart.ofName? fields.back!.text).isSome &&
        c.logicalFrame && !c.hasPlace root.text then
      for drop in [1:fields.size] do
        let n := fields.size - drop
        unless (EncodingPart.ofName? fields[n]!.text).isSome do break
        let typeName := fun () => (callName root (fields.extract 0 (n-1))).text
        if let some v := c.endpoint? root.text fields[n-1]!.text typeName then
          return (fields.extract n fields.size).foldl .field (v.expr root)
  return fields.foldl .field (c.placeExpr root)

/-- A trailing dimension admits arithmetic without ending a type
    argument. Outside it, a right shift can close two argument lists. -/
def Parser.angleDepth (prior word : String) (depth : Nat) (inCount : Bool) : Option Nat :=
  if inCount then
    if Identifier.valid word || word.front.isDigit || [".",":","+","-","*","/","%","]"].contains word
    then some depth else none
  else match word with
  | "<" => some (depth+1)
  | ">" => match depth with | d+1 => some d | _ => none
  | "&" => if ["<",","].contains prior then some depth else none
  | ">>" => match depth with | d+2 => some d | _ => none
  | _ => if Identifier.valid word || word.front.isDigit || [",",".","-","["].contains word then some depth else none

/-- Look ahead through balanced arguments. A call begins exactly at
    the first parenthesis following the last closing angle. -/
def Parser.angleEnd (tokens : Array Token) (pos depth : Nat) (inCount := false) : Option Nat :=
  if h : pos < tokens.size then
    let word := tokens[pos].text
    match Parser.angleDepth tokens[pos-1].text word depth inCount with
    | none => none
    | some 0 => if tokens[pos+1]?.any (·.text == "(") then some (pos+1) else none
    | some (n+1) => Parser.angleEnd tokens (pos+1) (n+1) (if inCount then word != "]" else word == "[")
  else none
termination_by tokens.size - pos

/-- A dotted index can read a field of a lexical place. -/
def Cursor.placeBefore (c : Cursor) : Nat → Bool
  | 0 => false
  | i+1 =>
    if i > 0 && c.tokens[i-1]!.text == "." then c.placeBefore (i-1) else
    c.shadows c.tokens[i]!.text

/-- Static columns and scalar bits can be indexed without a local place. -/
def Cursor.indexesValue (c : Cursor) (stop : Nat) : Bool := Id.run do
  for i in [c.pos+2:stop] do
    if c.tokens[i]!.text != "[" then continue
    if c.placeBefore i then return true
    let key := c.tokens[i-1]!
    if c.tokens[i-2]!.text == "." then
      let owner := c.tokens[i-3]!
      -- A literal or property can supply bits. A module can also export
      -- a type called bits, as in pkg.bits[2].
      if key.text == "bits" && (owner.text.front.isDigit || c.tokens[i-4]!.text == ".") then return true
      if c.isTable owner (some key.text) then return true
    else if key.isColumn || c.isTable key none then return true
  return false

/-- Joining a type's tokens must not turn separate words into one integer. -/
def Parser.splitNumber? (ts : Array Token) (first stop : Nat) : Option Token :=
  if first+1 < stop then
    let next := ts[first+1]!
    if ts[first]!.text.front.isDigit && (next.text.front.isAlphanum || next.text.front == '_') then
      some next
    else Parser.splitNumber? ts (first+1) stop
  else none
termination_by stop - first

def Parser.checkNumerals (ts : Array Token) (first stop : Nat) : Parse Unit :=
  match Parser.splitNumber? ts first stop with
  | none => pure ()
  | some t => syntaxError t "write one integer or separate terms with an operator"

/-- A template can combine several lexical origins inside one type.
    Keep dotted names together and leave the lender after @ untouched. -/
def bindTypeNames (resolve : Site → String → String) (ts : List Token) : String := Id.run do
  let flush := fun (word : Option Token) => word.elim "" fun t => resolve t.toSite t.text
  let mut out := ""
  let mut word := none
  let mut lender := false
  for token in ts do
    let t := if lender then token.unquoted else token.callee.unquoted
    if !lender && (t.text.front.isAlphanum || t.text.front == '_' || t.text == ".") then
      word := some (word.elim t fun root => {root with text := root.text ++ t.text})
    else
      out := out ++ flush word ++ t.text
      word := none
      lender := lender || t.text == "@"
  return out ++ flush word

/-- Form a specialized callee from the consumed tokens, at the root
    name's source location. Failed lookahead leaves the comparison
    operator for the expression reader. -/
def Parser.applicationName (root : Token) : Parse Token := do
  let c ← get
  let next := (← peek).text
  if !c.logicalFrame then return root
  let root := root.unquoted
  if next != "<" then return if next == "(" then root.callee else root
  let some pos := Parser.angleEnd c.tokens (c.pos+1) 1 | return root
  let args := (c.tokens.extract c.pos pos).toList
  -- In f(n < cells[0], n > (1)), the two comparisons span a
  -- balanced angle pair. Only an indexed value competes with a type
  -- dimension. An empty () cannot be a comparison's right operand.
  if !c.tokens[pos+1]?.any (·.text == ")") && args.any (·.text == ",") && c.indexesValue pos then return root
  Parser.checkNumerals c.tokens c.pos pos
  let suffix := match c.typeName? with
    | some resolve => bindTypeNames resolve args
    | none => String.join (args.map (·.callee.text))
  set {c with pos}
  let name := root.callee
  return {name with text := name.text ++ suffix}

@[inline] def Parser.recordCall (name : Token) : Parse Unit := do
  if let some calls := (← get).collectedCalls then
    modify fun st => {st with collectedCalls := some (name.text :: calls)}

end Vive.Surface
