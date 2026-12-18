-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Source.TypeGroups
import Vive.Source.RecordSyntax
import Vive.Core.TypeSyntax
import Vive.Surface.Syntax.Scope
import Vive.Surface.Frame.Family.Private
import Vive.Surface.Frame.Logical.Rows
import Vive.Surface.Lexer
import Vive.Surface.Intrinsic
import Vive.Surface.Pass.Recursion

/-! The token stream and its lexical context. Reading names and literals
    does not require the recursive expression or statement grammar. -/
namespace Vive.Surface

/-- The written type operands supplied by an earlier signature. -/
structure SignatureTypes where
  first : Nat
  stop : Nat
  names : Std.HashMap String String
  lookup? : Option TypeLookup := none
  inherited : Bool := false

/-- Restore these names together when a block ends. -/
structure Cursor.Lexical where
  values? : Option ValueNames := none
  placeNames : Std.HashSet String := {}
  fieldNames : NamedPlaces := {}
  deriving Inhabited

/-- The file and definition sites stay fixed while the parser advances. -/
structure Cursor.Context where
  path : String
  placeVisible : Token → Bool := fun _ => true
  encoding? : Token → String → Bool → Option String := fun _ _ _ => none
  scalarEndpoint? : Option Token → String → NumericMember → Option ScalarEndpoint := fun _ _ _ => none
  typeName? : Option TypeLookup := none
  typeParams : List String := []
  signatureTypes? : Option SignatureTypes := none
  deriving Inhabited

structure Cursor extends Cursor.Lexical, Cursor.Context where
  tokens : Array Token
  pos : Nat := 0
  deriving Inhabited

def Cursor.placeExpr (c : Cursor) (t : Token) : Expr :=
  match if t.isColumn then none else (c.fieldNames[t.text]?).filter (fun _ => c.placeVisible t) with
  | none => .name t
  | some path => path.expression t c.values?

def Cursor.hasPlace (c : Cursor) (name : String) :=
  c.placeNames.contains name

@[inline] def Cursor.hasPlaceAt (c : Cursor) (t : Token) :=
  let name := if t.role matches .rowPlace .. then t.text.takeWhile (· != '.') else t.text
  c.hasPlace name && c.placeVisible t

@[inline] def booleanWord (word : String) := word == "true" || word == "false"

/-- A contextual keyword can also denote a fragment's private place. -/
@[inline] def Token.placeKey (t : Token) : Token :=
  match t.role with
  | .privateWord name _ => {t with text := name, role := .spelling t.text}
  | _ => t

/-- Resolve a backtick spelling only after recognizing the token's role.
    A quoted keyword can then denote a place without shadowing the keyword. -/
@[inline] def Token.unquoted (t : Token) : Token :=
  if t.text.front == '`' then {t with text := Identifier.inside t.text} else t

/-- A selected receiver can hold several independently quoted fields. -/
private def receiverPath (t : Token) : Token :=
  if !t.text.contains '.' then t.unquoted else
  let fields := (t.text.splitOn ".").map fun name =>
    if name.front == '`' then Identifier.inside name else name
  {t with text := String.intercalate "." fields}

@[inline] def Token.receiverName (root : Token) : Token :=
  let t := root.placeKey
  if t.role matches .rowPlace .. then receiverPath t else t.unquoted

/-- A static cell supplies a new lexical site. Preserve the printed
    sibling number without following the old argument's scope. -/
@[inline] def Token.atCell (t : Token) (site : Site) : Token :=
  let part := match site.part with
    | .assembled file line _ => SourcePart.assembled file line t.ordinal
    | _ => match t.part with
      | .grouped _ => t.part
      | .assembled _ _ i => if i == 0 then .whole else .grouped i
      | _ => .whole
  {t with part,role := .ordinary,sourceLine := site.sourceLine,sourceColumn := site.sourceColumn}

/-- Field labels, vacant arguments and generated private names can
    appear before the corresponding place is bound. -/
@[inline] def Cursor.acceptsName (c : Cursor) (name : String) :=
  Frame.placeWord name || c.hasPlace name

/-- A place shadows a type in a dotted expression. -/
@[inline] def Cursor.endpoint? (c : Cursor) (root : Token) (field : String) (typeName : Unit → String) : Option ScalarEndpoint :=
  (NumericMember.named? field).bind fun member =>
    if c.hasPlaceAt root then none else c.scalarEndpoint? (some root) (typeName ()) member

open scoped Pass.Recursion

abbrev Parse := Pass Cursor

/-- A line or header slice need not contain the lexer's end token. -/
def Cursor.terminal (ts : Array Token) : Token :=
  { (ts.back?.getD default) with text := "<eof>" }

@[inline] def Cursor.tokenAt (c : Cursor) (pos := c.pos) : Token :=
  (c.tokens[pos]?).getD (Cursor.terminal c.tokens)

@[inline] def peekAt (n : Nat := 0) : Parse Token := fun c => .ok (c.tokenAt (c.pos+n)) c
@[inline] def peek : Parse Token := fun c => .ok c.tokenAt c
@[inline] def take : Parse Token := do let t ← peek; modify fun s => {s with pos := s.pos+1}; return t
@[inline] def accept (spelling : String) : Parse Bool := do
  if (← peek).text != spelling then return false
  modify fun c => {c with pos := c.pos+1}; return true

def parseError (t : Token) (code msg : String) : Parse α := do
  liftM <| failAt (← get).path t.toSite code msg

def syntaxError (t : Token) (msg : String) : Parse α := parseError t "S_SYNTAX" msg

private def describe : String → String
  | ";" => "a line break"
  | "<indent>" => "an indented block"
  | "<dedent>" => "the end of the block"
  | other => other

def expect (spelling : String) : Parse Unit := do
  unless ← accept spelling do
    let t ← peek
    syntaxError t s!"expected {describe spelling}, found {describe t.text}"

/-- A selected name can be an operand. Only the written syntax can
    choose a binding mode, control word or separator. -/
@[inline] def requireLexical (t : Token) : Parse Unit := do
  unless t.lexical do syntaxError t s!"write '{t.text}' directly here"

@[inline] def takeKeyword : Parse Unit := do requireLexical (← take)

@[inline] def acceptKeyword (spelling : String) : Parse Bool := do
  if (← peek).text != spelling then return false
  takeKeyword
  return true

def expectKeyword (spelling : String) : Parse Unit := do
  let t ← peek
  expect spelling
  requireLexical t

@[inline] def Parser.fieldLabel (spelling : Token → Token := id) (physical := false) : Parse Token := do
  let label := spelling (← take)
  unless Identifier.valid label.text || (physical && Frame.quotedName label.text) do
    syntaxError label "expected a field name"
  return if physical then label.unquoted else label

@[inline] def readName (valid : Cursor → String → Bool) : Parse Token := do
  let t ← take
  unless valid (← get) t.text do
    syntaxError t s!"expected an identifier, found '{t.text}'"
  return t

/-- Fields and places use contextual keyword spellings. -/
def identifier : Parse Token := readName Cursor.acceptsName

/-- Read an unreserved IDENT token. -/
def declaredName : Parse Token := readName (fun _ => validName)

/-- Read the maximal dotted suffix of a previously accepted name. -/
@[inline] def dottedFields (read : Parse Token) (root : String) : Parse String := do
  let mut name := root
  while ← accept "." do name := name ++ "." ++ (← read).text
  return name

/-- Read one declaration or member name, resolving backticks and the
    authored spelling of a private place at its own site. -/
def Parser.memberName (kind := "a catalog") : Parse Token := do
  let name := (← take).operandName
  unless Source.validMember name.text do
    syntaxError name s!"expected {kind} name, found '{name.text}'"
  return name.unquoted

def reference : Parse Token := do
  let root ← Parser.memberName
  return {root with text := ← dottedFields Parser.memberName root.text}

def referenceFields (root : String) := dottedFields declaredName root

/-- A qualified argument label is a path ending in a colon. Stop at
    the first token that cannot continue the path without consuming it. -/
def operandLabelAt (ts : Array Token) (pos : Nat) : Bool := Id.run do
  for i in [pos+1:ts.size:2] do
    match ts[i]!.text with
    | "." => continue
    | ":" => return true
    | _ => return false
  return false

def Cursor.hasOperandLabel (s : Cursor) := operandLabelAt s.tokens s.pos

def Parser.operandLabel : Parse (Token × Token) := do
  let root ← fieldLabel Token.operandName true
  let key ← dottedFields (fieldLabel id true) root.text
  let colon ← peek
  expect ":"
  return ({root with text := key},colon)

def Parser.power (s : String) : Nat :=
  if s.utf8ByteSize > 3 then 0 else
  match s.front with
  | '|' => match s with | "|" => 6 | "||" => 1 | _ => 0
  | '&' => match s with | "&" => 8 | "&&" => 2 | _ => 0
  | '=' | '!' => match s with | "==" | "!=" => 4 | _ => 0
  | '<' => match s with | "<" | "<=" => 4 | "<<" | "<<%" => 9 | _ => 0
  | '>' => match s with | ">" | ">=" => 4 | ">>" | ">>%" => 9 | _ => 0
  | '^' => match s with | "^" => 7 | _ => 0
  | '+' | '-' => match s with | "+" | "-" | "+%" | "-%" => 10 | _ => 0
  | '*' | '/' | '%' => match s with | "*" | "/" | "%" | "*%" => 11 | _ => 0
  | _ => 0

def number (t : Token) : Parse Nat := do
  let raw := t.text
  let some n := number.value? raw | syntaxError t "invalid numeric literal"
  return n

def Parser.signedNumber : Parse Int := do
  let neg ← accept "-"
  let n : Int := Int.ofNat (← number (← take))
  return if neg then -n else n

def integerLimit? (d : Core.IntRep) (key : String) : Option Int :=
  (NumericMember.named? key).bind (·.bound? d.lower d.upper)

def Parser.declaredInteger (limits := true) : Parse Int := do
  let neg ← accept "-"
  let name ← take
  let some bounds := Intrinsic.integer? name.text | do
    let n := Int.ofNat (← number name)
    return if neg then -n else n
  if ← accept "(" then
    let n ← Parser.signedNumber
    expect ")"
    unless (Core.IntDomain.full bounds).contains n do
      syntaxError name s!"'{n}' is outside {name.text}"
    return if neg then -n else n
  if neg || !limits then syntaxError name "expected a typed integer literal"
  expect "."
  let key ← take
  let some value := integerLimit? bounds key.text | syntaxError key "expected min or max"
  return value

@[inline] def transferWord (name : String) := name == "edit" || name == "move"

/-- A mode before a place, quoted operand or private name is a prefix.
    A comma, selector or closing delimiter leaves the name bare. -/
@[inline] def transferOperand (word : String) :=
  let c := word.front
  c.isAlpha || c == '_' || c == '"' || c == '`' || c == '#'

@[inline] def accessPrefix (word next : String) :=
  (word == "&" && next != "(") || (transferWord word && transferOperand next)

def Cursor.fieldExpr (c : Cursor) (root : Token) (fields : Array Token) : Expr := Id.run do
  if !fields.isEmpty then
    let typeName := fun () => (callName root fields.pop).text
    if let some value := c.endpoint? root fields.back!.text typeName then
      -- An explicit encoding has type word, even on a literal endpoint.
      if fields.back!.text == "bits" then
        return .field (value.expr root) fields.back!
      return value.expr root
    -- Keep the longest resolved endpoint (such as f32.nan.bits)
    -- before applying representation selectors in source order.
    if fields.size > 1 && (EncodingPart.ofName? fields.back!.text).isSome && !c.hasPlaceAt root then
      for drop in [1:fields.size] do
        let n := fields.size - drop
        unless (EncodingPart.ofName? fields[n]!.text).isSome do break
        let typeName := fun () => (callName root (fields.extract 0 (n-1))).text
        if let some v := c.endpoint? root fields[n-1]!.text typeName then
          return (fields.extract n fields.size).foldl .field (v.expr root)
  return fields.foldl (selectedField c.values?) (c.placeExpr root)

/-- Level one encloses a typed integer. An array dimension starts
    at two and counts its own unmatched parentheses. -/
@[inline] def Parser.countAfter (level : Nat) (word : String) :=
  if level == 0 then if word == "[" then 2 else (word == "(").toNat
  else if word == "(" then level+1
  else if word == ")" then level-1 else if word == "]" then 0 else level

@[inline] def negativeCell (s : String) :=
  s.front == '-' && (s.get ⟨1⟩).isDigit

@[inline] def Parser.angleWord (word : String) :=
  Identifier.valid (Source.memberName word) true || word.front.isDigit || negativeCell word

@[inline] def Parser.angleDepth (prior word : String) (depth level : Nat) : Option Nat :=
  if level > 0 then
    let inside := if level == 1 then
      if prior == "(" || prior == "-" then
        (prior == "(" && word == "-") || (number.value? word).isSome
      else word == ")"
    else
      match word with
      | "]" => level == 2
      | ")" => level > 2
      | _ => angleWord word || [".","::","+","-","*","/","%","("].contains word
    if inside then some depth else none
  else match word with
  | "<" => some (depth+1)
  | ">" => match depth with | d+1 => some d | _ => none
  | "&" => if ["<",","].contains prior then some depth else none
  -- A top-level annotation groups punctuation for the type reader to diagnose.
  | "-" => if depth == 0 || ["<",","].contains prior then some depth else none
  | ">>" => match depth with | d+2 => some d | _ => none
  -- At depth one two adjacent comparison arguments can look like a type application.
  | "(" => if depth > 1 && (Intrinsic.integer? prior).isSome then some depth else none
  | _ => if angleWord word || [",",".","["].contains word then some depth else none

/-- Parentheses in a type argument may belong to a checked range bound.
    Other calls can be operands of adjacent comparisons. -/
def Parser.rangeSite (tokens : Array Token) (pos : Nat) : Bool := Id.run do
  for back in [:pos] do
    let i := pos-1-back
    if tokens[i]!.text != "<" then continue
    unless tokens[i-1]!.operandName.text matches "range" | "`range`" do return false
    let .ok (valid,c) := Pass.finish bounds {path := "",tokens,pos := i+1} | return false
    return valid && pos < c.pos && (c.tokenAt.text matches ">" | ">>")
  return false
where
  bounds : Parse Bool := do
    discard (Parser.declaredInteger false)
    expect ","
    discard (Parser.declaredInteger false)
    if ← accept "," then return (Core.IntRep.ofName? (← take).operandName.unquoted.text).isSome
    return true

@[inline] def Parser.angleAt (tokens : Array Token) (pos depth level : Nat) :=
  let word := tokens[pos]!.operandName.text
  if level == 0 && word == "(" && !Parser.rangeSite tokens pos then none
  else Parser.angleDepth tokens[pos-1]!.operandName.text word depth level

/-- Read a private key in a type argument at its authored spelling.
    The argument list must end before a call or a member. -/
def Parser.angleEnd (tokens : Array Token) (pos depth : Nat) (level := 0) : Option Nat :=
  if h : pos < tokens.size then
    let word := tokens[pos].operandName.text
    match Parser.angleAt tokens pos depth level with
    | none => none
    | some 0 => if tokens[pos+1]?.any (fun t => t.text == "(" || t.text == ".") then some (pos+1) else none
    | some (n+1) => Parser.angleEnd tokens (pos+1) (n+1) (Parser.countAfter level word)
  else none
termination_by tokens.size - pos

/-- A gap before the opener selects comparison. Inserted tokens can
    share their predecessor's position. -/
@[inline] def Parser.applicationStart (root next : Token) :=
  next.text == "<" &&
    (root.atEnd (fun l c => next.line == l && next.column == c) || root.insertedBefore next)

@[inline] def Parser.applicationEnd (tokens : Array Token) (i : Nat) (root next : Token) :=
  if Parser.applicationStart root next then angleEnd tokens (i+1) 1 else none

/-- A type's spelling may join names to punctuation, but never to another word. -/
def Parser.splitWord? (ts : Array Token) (first stop : Nat) : Option Token :=
  if first+1 < stop then
    let next := ts[first+1]!.operandName
    let word := fun (c : Char) => c.isAlphanum || (c == '_' || c == '`')
    if word ts[first]!.operandName.text.front && word next.text.front then
      some next
    else Parser.splitWord? ts (first+1) stop
  else none
termination_by stop - first

def Parser.checkTypeWords (ts : Array Token) (first stop : Nat) : Parse Unit :=
  match Parser.splitWord? ts first stop with
  | none => pure ()
  | some t => syntaxError t "keep the name or integer together, or insert a comma or operator"

namespace Frame.Dimension

/-- A count follows a comma in an explicit array or opens a trailing
    dimension. Counts contain no nested type arguments or indexes. -/
def stop? (ts : Array Token) (start : Nat) (suffix := false) : Option Nat := Id.run do
  for i in [start:ts.size] do
    let token := ts[i]!.text
    if (if suffix then token == "]" else token == ">" || token == ">>") then
      if i == start || (i == start+1 && ts[start]!.text.front.isDigit) then return none
      -- A malformed spelling like `1 2+3` must not reuse the binding for `12+3`.
      return if (Parser.splitWord? ts start i).isNone then some i else none
    if [",", "<", "[", "]", ">", ">>"].contains token then return none
  return none

/-- A count belongs to its explicit array head or its bracket suffix. -/
structure Count where
  first : Nat
  stop : Nat
  owner : Nat

/-- Find explicit counts and possible bracket dimensions. The
    enclosing row determines which bracket suffixes index values. -/
def uses (ts : Array Token) (suffixes := true) : Array Count := Id.run do
  let mut arrays : List (Option Nat) := []
  let mut uses := #[]
  for i in [:ts.size] do
    match ts[i]!.text with
    | "<" => arrays := (if Logical.Rows.arrayHead ts[i-1]!.text then some (i-1) else none) :: arrays
    | ">" => arrays := arrays.drop 1
    | ">>" => arrays := arrays.drop 2
    | "," | "[" =>
      let suffix := ts[i]!.text == "["
      if suffix && !suffixes then continue
      let some owner := if suffix then some (i+1) else arrays.headD none | continue
      if let some stop := stop? ts (i+1) suffix then
        uses := uses.push ⟨i+1,stop,owner⟩
    | _ => pure ()
  return uses

end Frame.Dimension

/-- A minus sign can introduce a signed bound or subtract in an array
    count. A trailing hyphen can share the closing angle token (`->`).
    A hyphenated identifier travels as one quoted token. -/
def Parser.bareHyphen? (ts : Array Token) : Option Token := Id.run do
  let ranges := Frame.Dimension.uses ts
  for t in ts, i in [:ts.size] do
    if t.text.front == '-' && i > 0 && !(ts[i-1]!.text matches "(" | "<" | ",") &&
        !ranges.any (fun r => r.first ≤ i && i < r.stop) then return some t
  return none

@[inline] def Parser.typeHyphen? (s : Cursor) (stop : Nat) (raw : String) :=
  if s.pos+1 < stop && raw.contains '-' then Parser.bareHyphen? (s.tokens.extract s.pos stop) else none

def Parser.hyphenIssue (t : Token) : SyntaxIssue :=
  ⟨t,"quote a hyphenated type name with backticks"⟩

/-- Keep dotted names together and leave the lender after @ untouched. -/
def bindTypeNames (resolve : TypeLookup) (ts : List Token) : SyntaxResult String := do
  let flush := fun (word : Option Token) => word.elim (.ok "") fun t =>
    match t.role with
    | .signatureType key => .ok key
    | _ => resolve.bindAt t.toSite t.text
  let mut out := ""
  let mut word := none
  let mut lender := false
  let mut carrier := ""
  for token in ← resolve.counts ts do
    let t := if lender then token.placeKey.unquoted else token.callee.operandName.unquoted
    if !lender && (t.text.front.isAlphanum || t.text.front == '_' || t.text == ".") then
      word := some (word.elim t fun root => {root with text := root.text ++ t.text})
    else
      let name := word.elim "" (·.text)
      let part ← if t.text == ">" && (Core.TypeExpr.packed? carrier [.app name []]).isSome then pure name else flush word
      out := out ++ part ++ t.text
      carrier := if t.text == "<" then name else ""
      word := none
      lender := lender || t.text == "@"
  return out ++ (← flush word)

/-- A worker supplied as one symbol owns its entire type argument list. -/
def capturedName (resolve : TypeLookup) (owner : Token) (raw : String) : SyntaxResult String := do
  let name := raw.takeWhile (· != '<')
  let suffix := raw.drop name.length
  let atom := (suffix.drop 1).dropRight 1
  if suffix.back == '>' && Identifier.valid atom then
    let ty ← resolve.bindAt owner.toSite atom
    return if ty == atom then raw else name ++ "<" ++ ty ++ ">"
  let .ok args := lex "" suffix 1 | throw (SyntaxIssue.missing owner)
  -- Keep adjacent words distinct so the type reader can report the invalid name.
  if (Parser.splitWord? args 0 args.size).isSome then return raw
  return name ++ (← bindTypeNames resolve (args.pop.toList.map fun t => owner.toSite.token t.text))

@[inline] def typeSpelling : SyntaxResult α → Parse α
  | .ok ty => pure ty
  | .error e => syntaxError e.token e.message

def typeArguments (resolve? : Option TypeLookup) (args : List Token) : SyntaxResult String := do
  if args.any (·.text.front == '-') then
    if let some t := Parser.bareHyphen? args.toArray then throw (Parser.hyphenIssue t)
  match resolve? with
  | some resolve => bindTypeNames resolve args
  | none => .ok (String.join (args.map (·.callee.operandName.text)))

/-- Keep the quote through type application and dotted selection. -/
@[inline] def Token.callKey (root : Token) : Token :=
  let t := root.receiverName.callee
  if root.operandName.text.front == '`' then
    {t with role := .declared t.operandName.unquoted.text t.isConstructor}
  else t

@[inline] def Token.boundKey (root : Token) (resolve? : Option TypeLookup) : SyntaxResult Token := do
  let key := root.callKey
  let some resolve := resolve? | return key
  unless key.text.back == '>' do return key
  return {key with text := ← capturedName resolve root key.text}

/-- Form a specialized name from the consumed tokens, at the root
    name's source location. Failed lookahead leaves the comparison
    operator for the expression reader. -/
def Parser.applicationName (root : Token) : Parse Token := do
  let c ← get
  let next ← peek
  let some pos := Parser.applicationEnd c.tokens c.pos root next
    | typeSpelling (if next.text == "(" then root.boundKey c.typeName? else .ok root.receiverName)
  let args := (c.tokens.extract c.pos pos).toList
  Parser.checkTypeWords c.tokens c.pos pos
  let suffix ← typeSpelling (typeArguments c.typeName? args)
  set {c with pos}
  let name := root.callKey
  return {name with text := name.text ++ suffix}

end Vive.Surface
