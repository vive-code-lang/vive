-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.IntegerOp
import Vive.Surface.Lexer
import Vive.Surface.Pass.Recursion
import Vive.IEEE.Format
import Vive.Identifier
import Std

namespace Vive.Surface

inductive TypeRef where
  | named (token : Token)
  | host (token : Token)
  | result (ok err : Token)
  deriving Inhabited, Repr

def TypeRef.spelling : TypeRef → String
  | .named n => n.text | .host n => "host " ++ n.text
  | .result ok err => "Result[" ++ ok.text ++ "," ++ err.text ++ "]"

mutual
  inductive Expr where
    | literal (token : Token) (value : Nat)
    | boolean (site : Site) (value : Bool)
    | name (token : Token)
    | unary (op : Token) (arg : Expr)
    | binary (op : Token) (lhs rhs : Expr)
    | call (name : Token) (args : Array Expr)
    | matchValue (keyword : Token) (scrutinee : Expr) (arms : Array (Token × Array Token × Token × Expr))
    | field (root : Expr) (name : Token)
    | index (root : Expr) (site : Site) (position : Expr)
    | window (root : Expr) (site : Site) (first stop : Expr)
    | propagate (token : Token) (arg : Expr)
    | spawn (group : Token) (body : Array Stmt)
    | awaitTask (token : Token) (arg : Expr)
    deriving Inhabited, Repr

  inductive Stmt where
    | bind (name : Token) (annotation : Option Token) (value : Expr)
    | assign (name : Token) (value : Expr)
    | store (name : Token) (index value : Expr)
    | ret (s : Site) (value : Option Expr)
    | branch (condition : Expr) (yes no : Array Stmt)
    | loop (condition : Expr) (body : Array Stmt)
    | count (name : Token) (bound : Expr) (body : Array Stmt)
    | transfer (token : Token)
    | matchValue (token : Token) (value : Expr) (arms : Array (Token × Array Token × Array Stmt))
    | patternBind (tag : Token) (names : Array Token) (value : Expr) (failure : Array Stmt)
    | unpack (token : Token) (names : Array Token) (value : Expr)
    | assignField (name field : Token) (value : Expr)
    | capture (name : Token) (value : Expr)
    | taskScope (group : Token) (body : Array Stmt)
    | usingOwner (policy name : Token) (value : Expr)
    deriving Inhabited, Repr
end

def inclusiveRange? : String → Option Bool
  | "in .." => some false
  | "in ..=" => some true
  | _ => none

def membership (op : String) := op == "in []" || op == "in bytes" || (inclusiveRange? op).isSome

/-- A synthesized integer has a location but no authored spelling. -/
def Expr.literalAt (site : Site) (n : Nat) : Expr := .literal (site.token "") n

def Expr.site : Expr → Site
  | .literal t _ => t.toSite
  | .boolean s _ | .index _ s _ | .window _ s .. => s
  | .name t | .unary t _ | .binary t .. | .call t _ | .field _ t |
    .propagate t _ | .spawn t _ | .awaitTask t _ | .matchValue t .. => t.toSite

def Stmt.site : Stmt → Site
  | .ret s _ => s
  | .branch e .. | .loop e _ => e.site
  | .bind t .. | .assign t _ | .store t .. | .count t .. | .transfer t | .matchValue t .. |
    .patternBind t .. | .unpack t .. | .assignField t .. | .capture t _ | .taskScope t _ |
    .usingOwner t .. => t.toSite

abbrev StatementHeads := Std.HashMap (Nat × Nat) Token

inductive EncodingPart where
  | bits | msb | low | high

def EncodingPart.ofName? : String → Option EncodingPart
  | "bits" => some .bits
  | "msb" => some .msb
  | "low" => some .low
  | "high" => some .high
  | _ => none

/-- Recognize a numeric type member before resolving the qualified type. -/
inductive NumericMember where
  | lower | upper | width | bitMask | msbMask | signed | exponentBits | fractionBits | bias | infinity | nan | bits

def NumericMember.named? : String → Option NumericMember
  | "min" => some .lower
  | "max" => some .upper
  | "bit_width" => some .width
  | "bit_mask" => some .bitMask
  | "msb_mask" => some .msbMask
  | "is_signed" => some .signed
  | "inf" => some .infinity
  | "nan" => some .nan
  | "bits" => some .bits
  | "fraction_bits" => some .fractionBits
  | "exponent_bits" => some .exponentBits
  | "exponent_bias" => some .bias
  | _ => none

inductive ScalarEndpoint where
  | integer (value : Int)
  | floating (precision : IEEE.Precision) (bits : Nat)

inductive MemberAccess where
  | field (name : String)
  | window

/-- The receiver selected before a visible member access. -/
inductive MemberOwner where
  | child (name : String)
  | payload

/-- The floating form is a resolved bit constructor. Its internal call spelling
    keeps subsequent lookup independent of local methods and type aliases. -/
def ScalarEndpoint.expr (root : Token) : ScalarEndpoint → Expr
  | .integer value =>
    let magnitude := Expr.literalAt root.toSite value.natAbs
    if value < 0 then .unary {root with text := "-"} magnitude else magnitude
  | .floating p bits => .call (root.toSite.token ("literal " ++ p.spelling)) #[.literalAt root.toSite bits]

structure ValueNames where
  byteAddress? : Expr → Option Expr := fun _ => none
  find? : String → Except String (Option Nat) := fun _ => pure none
  reflects : String → Bool := fun _ => false
  selected? : Option (Expr → MemberAccess → Option MemberOwner) := none
  column? : String → String → Except String (Option (String × Nat)) := fun _ _ => pure none

/-- The base and saved offsets name physical places. Rebuilding the
    path at a use postpones element checks until the selected operation. -/
inductive PlaceIndex where
  | literal (value : Nat)
  | saved (slot : String)
  deriving Inhabited

structure NamedPlace where
  ty : String
  root : String
  fields : List String
  items : List (PlaceIndex × List String) := []
  deriving Inhabited

def NamedPlace.projected (path : NamedPlace) : Bool :=
  !(path.fields.isEmpty && path.items.isEmpty)

def NamedPlace.spelling (path : NamedPlace) : String :=
  path.items.foldl (fun base (i,fs) =>
    let idx := match i with | .saved n => n | .literal v => toString v
    ".".intercalate ((base ++ "[" ++ idx ++ "]") :: fs)) (".".intercalate (path.root :: path.fields))

def NamedPlace.expression (path : NamedPlace) (useSite : Token) : Expr :=
  let alias := fun text => { useSite with text, role := .spelling useSite.tagName }
  let fields := fun (e : Expr) (fs : List String) => fs.foldl (fun x f => .field x (alias f)) e
  let root := fields (.name (alias ("#" ++ path.root))) path.fields
  path.items.foldl (fun e (i,fs) =>
    let index_ := match i with
      | .saved n => Expr.name (alias ("#" ++ n))
      | .literal v => Expr.literal (alias (toString v)) v
    fields (.index e useSite.toSite index_) fs) root

def NamedPlace.append (path : NamedPlace) (fields : List String) (ty : String) : NamedPlace :=
  match path.items.getLast? with
  | none => {path with ty,fields := path.fields ++ fields}
  | some (i,fs) => {path with ty,items := path.items.dropLast ++ [(i, fs ++ fields)]}

def NamedPlace.inputs (path : NamedPlace) : List String :=
  path.root :: path.items.filterMap fun | (.saved s,_) => some s | _ => none

def NamedPlace.capture (path : NamedPlace) (lookup : String → String) : NamedPlace :=
  { path with root := lookup path.root, items := path.items.map fun
    | (.saved s,fs) => (.saved (lookup s),fs)
    | item => item }

abbrev NamedPlaces := Std.HashMap String NamedPlace

namespace Frame

inductive PlaceNames where
  | alias (name : Token)
  | fields (names : List String) -- empty opens the whole record
  | remaining (bound : Std.HashSet String)

structure PlaceBinding where
  target : Token
  path : String
  names : PlaceNames
  items : List (Expr × List String) := []

structure Logical.Parameter where
  inputPath : List String := []
  name : String
  ty : String
  mode : String := ""
  opening? : Option PlaceBinding := none
  defaultValue? : Option Int := none
  captured : Bool := false
  deriving Inhabited

-- The header reader admits these names and modes for an input. A packed
-- group carries the same invariant when inserted without reading it again.
def Logical.Parameter.validInput (p : Logical.Parameter) :=
  (Identifier.valid p.name true && ["","out","edit","take","val"].contains p.mode) &&
    p.inputPath.all (Identifier.valid · true)

abbrev PublishedInputs := {ps : List Logical.Parameter // ps.all Logical.Parameter.validInput}

def PublishedInputs.check (ps : List Logical.Parameter) : Except String PublishedInputs :=
  if h : ps.all Logical.Parameter.validInput then .ok ⟨ps,h⟩ else .error "invalid published signature"

abbrev InputLookup := String → Option (Except String PublishedInputs)

structure InputScope where
  own : Std.TreeMap String PublishedInputs := {}
  inherited? : Option InputLookup := none
  deriving Inhabited

def InputScope.find? (s : InputScope) (name : String) :=
  (s.own[name]?).map Except.ok <|> s.inherited?.bind (· name)

structure PlaceTypes where
  groups : InputScope := {}
  inputOpenings : Std.HashMap String PlaceBinding := {}
  named : Std.HashMap String String := {}
  defaultType : Option String := none
  editInputs : Std.HashSet String := {}
  inlineOpen : Bool := false
  deriving Inhabited

/-- Every parsed header retains its lexical signatures for local procedures. -/
abbrev Logical.Signatures := Std.TreeMap String (Array Token)

structure HeaderScope where
  signatures : Logical.Signatures := {}
  defaults : PlaceTypes := {}
  deriving Inhabited

end Frame

structure Cursor where
  values? : Option ValueNames := none
  usedMembers : Std.HashMap String Token := {}
  path : String
  tokens : Array Token
  pos : Nat := 0
  recordHeads : Bool := false
  statementHeads : StatementHeads := {}
  placeNames : Std.HashSet String := {}
  procedureNames : Std.HashMap String String := {}
  collectedCalls : Option (List String) := none
  logicalFrame : Bool := false
  fieldNames : NamedPlaces := {}
  scalarEndpoint? : String → NumericMember → Option ScalarEndpoint := fun _ _ => none
  frameHeaders : Frame.HeaderScope := {}
  deriving Inhabited

/-- Recover a bare spelling when a place alias is also a code name. An
    explicitly dotted field has no such spelling. -/
def Expr.bareName? : Expr → Option Token
  | .name n => some (n.toSite.token n.tagName)
  | .field _ f => f.constructorName.map f.toSite.token
  | .index _ site (.name idx) | .index _ site (.literal idx _) =>
    if idx.line == site.line && idx.column == site.column then idx.constructorName.map site.token else none
  | _ => none

/-- Recover a named place after expansion of its saved indices. A
    written member after the alias remains a separate field selector. -/
def Expr.namedSelector? (src : Expr) : Option (Token × List String) :=
  if let some spelling := src.bareName? then some (spelling,[]) else
    match src with
    | .field base member => do
      let (root,path) ← base.namedSelector?
      return (root,path ++ [member.text])
    | _ => none

def Cursor.placeExpr (c : Cursor) (t : Token) : Expr :=
  match c.fieldNames[t.text]? with
  | none => .name t
  | some path => path.expression t

def Cursor.hasPlace (c : Cursor) (name : String) :=
  c.placeNames.contains name || c.procedureNames.contains name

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

private def keywords : Std.HashSet String := .ofList ["module","import","pub","domain","sum","resource","type","record","interface",
      "impl","const","view","edit","take","using","return","if","else","while","for","parallel","in","match",
      "scope","break","continue","unsafe","spawn","await","true","false"]

def reserved (name : String) := keywords.contains name

def validName (name : String) : Bool := Identifier.valid name && !reserved name

def Parser.fieldLabel : Parse Token := do
  let label ← take
  unless Identifier.valid label.text do syntaxError label "expected a field name"
  return label

def identifier : Parse Token := do
  let t ← take
  unless validName t.text || (← get).hasPlace t.text do
    syntaxError t s!"expected an identifier, found '{t.text}'"
  return t

/-- Read the maximal dotted suffix of a previously accepted name. -/
def referenceFields (root : String) : Parse String := do
  let mut name := root
  while ← accept "." do name := name ++ "." ++ (← identifier).text
  return name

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
  | '=' | '!' => if s == "==" || s == "!=" then 3 else 0
  | '<' | '>' => if s == "<<" || s == ">>" then 9 else 4
  | '^' => 7
  | '+' | '-' => if s == "->" then 0 else 10
  | '*' | '/' | '%' => 11
  | _ => 0

open Lexer (ascii digit hexDigit) in
/-- Numeric tokens are ASCII. Accumulate directly while checking separators. -/
def number.readDigits (raw : String) (hex : Bool) (i n : Nat) (needsDigit : Bool) : Option Nat :=
  if h : i < raw.utf8ByteSize then
    let c := raw.getUtf8Byte i h
    if c == ascii '_' && !needsDigit then number.readDigits raw hex (i+1) n true
    else if digit c then number.readDigits raw hex (i+1) (n*(if hex then 16 else 10) + (c-ascii '0').toNat) false
    else if hex && hexDigit c then number.readDigits raw hex (i+1) (n*16 + ((c ||| 32).toNat - 'a'.toNat + 10)) false
    else none
  else if needsDigit then none else some n

def number.value? (raw : String) :=
  let hex := raw.startsWith "0x"
  number.readDigits raw hex (if hex then 2 else 0) 0 true

def number (t : Token) : Parse Nat := do
  let raw := t.text
  let some n := number.value? raw | syntaxError t "invalid numeric literal"
  return n

/-- A local or a field alias takes precedence over a code import. -/
abbrev Cursor.shadows (c : Cursor) (name : String) := c.hasPlace name || c.fieldNames.contains name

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
    return some (.index (.name (key.toSite.token table)) field.toSite (imported key n))
  | .error msg => syntaxError key msg

/-- A plain replacement or a numeric update of a binding or single field. -/
def Parser.assignmentOp (dotted : Bool) : Parse (Option Token) := do
  if ← accept "=" then return none
  let t ← peek
  unless (IntegerOp.parse? t.text).isSome do
    if dotted then parseError t "S_UNSUPPORTED" "dotted statement is outside field replacement"
    else syntaxError t s!"expected =, found {t.text}"
  discard take
  expect "="
  return some t

@[inline] def Parser.updated (op : Option Token) (prior rhs : Expr) : Expr :=
  op.elim rhs (fun t => .binary t prior rhs)

def Parser.setMember (t : Token) : Parse Expr := do
  if t.text == "-" then
    let n ← take
    return .unary t (.literal n (← number n))
  if t.text.front.isDigit then return .literal t (← number t)
  let member ← if validName t.text then openedLiteral? t else pure none
  let some literal := member | syntaxError t "expected a literal set member"
  return literal

def Parser.patternPayloads : Parse (Array Token) := do
  unless ← accept "(" do return #[]
  if (← peek).text == ")" then syntaxError (← peek) "nullary patterns use the bare alternative name, without parentheses"
  let mut names := #[← identifier]
  while ← accept "," do names := names.push (← identifier)
  expect ")"
  return names

/-- A call's located token covers its complete, possibly qualified callee name. -/
def callName (root : Token) (fields : Array Token) : Token :=
  if fields.isEmpty then root else {root with text := String.intercalate "." (root.text :: fields.toList.map (·.text))}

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

/-- Recover the spelling represented by a source coordinate in an editor diagnostic.
    Field reads have separate tokens; a qualified function call carries one name. -/
def tokenAtColumn (tokens : Array Token) (column : Nat) : Option Token := do
  let i ← tokens.findIdx? (·.column == column)
  let root := tokens[i]!
  let mut j := i+1
  let mut fields := #[]
  while (tokens[j]?).any (·.text == ".") do
    let some field := tokens[j+1]? | break
    unless validName field.text do break
    fields := fields.push field
    j := j+2
  return if (tokens[j]?).any (·.text == "(") then callName root fields else root

def Parser.closeBlock (opening : Token) : Parse Bool := do
  let t ← peek
  if ["<eof>","module","import","pub","domain","sum","resource"].contains t.text ||
      (t.text == "core" && (← peekAt 1).text == "{") then
    let where_ := if t.text == "<eof>" then "end of input" else "'" ++ t.text ++ "'"
    syntaxError t s!"expected '}}' before {where_} (block opened at {opening.line}:{opening.column})"
  accept "}"

/-- Read the items of a braced block, keeping the opening location
    for errors at a missing close. -/
@[inline] def Parser.braces (item : Parse α) : Parse (Array α) := do
  let opening ← peek
  expect "{"
  let mut items := #[]
  while !(← Parser.closeBlock opening) do items := items.push (← item)
  return items

/-- All three match forms have the same nonempty arm list and pattern
    headers. Statement and value forms interpret their bodies separately. -/
@[inline] def Parser.matchArms (body : Token → Array Token → Token → Parse α) : Parse (Array α) := do
  let opening ← peek
  let arms ← Parser.braces do
    let tag ← identifier
    let names ← Parser.patternPayloads
    let arrow ← peek
    expect "=>"
    body tag names arrow
  if arms.isEmpty then syntaxError opening "match requires at least one arm"
  return arms

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.braces_mono {γ α : Type} [PartialOrder γ]
    (item : γ → Parse α) (hf : monotone item) : monotone (fun k => Parser.braces (item k)) := by
  unfold Parser.braces
  repeat' first | assumption | apply monotone_const | monotonicity

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.matchArms_mono {γ α : Type} [PartialOrder γ]
    (body : γ → Token → Array Token → Token → Parse α) (hf : monotone body) :
    monotone (fun k => Parser.matchArms (body k)) := by
  unfold Parser.matchArms
  repeat' first | assumption | apply monotone_const | monotonicity
  exact fun a b h => hf a b h _ _ _

/-- Count each closing angle against an outstanding opener. A token
    spelling a right shift can close two nested argument lists. -/
def Parser.angleDepth (prior word : String) (depth : Nat) : Option Nat :=
  match word with
  | "<" => some (depth+1)
  | ">" => match depth with | d+1 => some d | _ => none
  | "&" => if ["<",","].contains prior then some depth else none
  | ">>" => match depth with | d+2 => some d | _ => none
  | _ => if Identifier.valid word || word.front.isDigit || [",",".","-"].contains word then some depth else none

/-- Look ahead through balanced arguments. A call begins exactly at
    the first parenthesis following the last closing angle. -/
def Parser.angleEnd (tokens : Array Token) (pos depth : Nat) : Option Nat :=
  if h : pos < tokens.size then
    match Parser.angleDepth tokens[pos-1].text tokens[pos].text depth with
    | none => none
    | some 0 => if tokens[pos+1]?.any (·.text == "(") then some (pos+1) else none
    | some (n+1) => Parser.angleEnd tokens (pos+1) (n+1)
  else none
termination_by tokens.size - pos

/-- Form a specialized callee from the consumed tokens, at the root
    name's source location. Failed lookahead leaves the comparison
    operator for the expression reader. -/
def Parser.applicationName (root : Token) : Parse Token := do
  let c ← get
  if !c.logicalFrame || (← peek).text != "<" then return root
  let some pos := Parser.angleEnd c.tokens (c.pos+1) 1 | return root
  let words := (c.tokens.extract c.pos pos).toList.map (·.text)
  set {c with pos}
  return {root with text := root.text ++ String.join words}

@[inline] def Parser.recordCall (name : Token) : Parse Unit := do
  if let some calls := (← get).collectedCalls then
    modify fun st => {st with collectedCalls := some (name.text :: calls)}

/-- The range head already matched a projected identifier. Resolve its
    place in the caller, including a local with a keyword spelling. -/
def Parser.rangeSource : Parse Expr := do
  let root ← take
  let mut source := (← get).placeExpr root
  while ← accept "." do source := .field source (← identifier)
  return source

def Parser.projectedArgument (gap : Token) : Parse Expr := do
  let source ← Parser.rangeSource
  if (← peek).text == ".." then return .binary gap source (.name (← take))
  return .field source gap

/-- The second coordinate of an endpoint window holds only the limit.
    The start is captured once by the ordinary window reader. -/
def Expr.windowEnd (dots : Token) (stop : Expr) : Expr :=
  .unary {dots with text := "window end"} stop

def Expr.windowEnd? : Expr → Option Expr
  | .unary {text := "window end", ..} stop => some stop
  | _ => none

def Parser.windowPrefix? (logical : Bool) : Parse (Option Token) := do
  if logical && (← peek).text == ".." then return some (← take)
  return none

/-- An indexed method keeps the written suffix as its callee token.
    The indexed place is the first argument, including its original
    subscript expressions. The bare dot is a contextual constructor. -/
def Token.indexedMethod? (t : Token) : Option String :=
  if t.text.startsWith "." && t.text != "." then some (t.text.drop 1) else none

private def Expr.afterIndex : Expr → Bool
  | .index .. => true
  | .field owner _ => owner.afterIndex
  | _ => false

def Expr.methodCandidate (base : Expr) (logical : Bool) (next : Token) : Bool :=
  logical && (next.text == "(" || next.text == "<") && base.afterIndex

def Expr.indexedMethodCall : Expr → Bool
  | .call t _ | .propagate _ (.call t _) => t.indexedMethod?.isSome
  | _ => false

@[inline] def Parser.arguments (read : Parse α) : Parse (Array α) := do
  if ← accept ")" then return #[]
  let mut args := #[]
  repeat
    args := args.push (← read)
    unless ← accept "," do break
  expect ")"
  return args

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.arguments_mono {γ : Type} [PartialOrder γ]
    (read : γ → Parse Expr) (hf : monotone read) : monotone (fun k => Parser.arguments (read k)) := by
  unfold Parser.arguments
  repeat' first | assumption | apply monotone_const | monotonicity

def Token.methodSuffix (method : Token) : Token := {method with text := "." ++ method.text}

@[inline] def Parser.selectMember (base : Expr) (field : Token) (logical : Bool)
    (read : Parse Expr) : Parse Expr := do
  unless base.methodCandidate logical (← peek) do return .field base field
  let method ← Parser.applicationName field
  unless ← accept "(" do return .field base field
  Parser.recordCall method.methodSuffix
  return .call method.methodSuffix (#[base] ++ (← Parser.arguments read))

open Lean.Order in
@[partial_fixpoint_monotone] theorem Parser.selectMember_mono {γ : Type} [PartialOrder γ]
    (base : Expr) (field : Token) (logical : Bool) (read : γ → Parse Expr) (hf : monotone read) :
    monotone (fun k => Parser.selectMember base field logical (read k)) := by
  unfold Parser.selectMember
  repeat' first | assumption | apply monotone_const | monotonicity

mutual
  def expression (minimum : Nat := 1) : Parse Expr := do
    let t ← peek
    let c ← get
    let spelling := if c.hasPlace t.text then "" else t.text
    if c.logicalFrame && ["edit","move","&"].contains spelling && (← peekAt 1).text != "(" then
      discard take
      return .unary t (← expression 12)
    let first ← Parser.primary t c.logicalFrame spelling
    let lhs ← Parser.postfix c.logicalFrame first
    Parser.operators c.logicalFrame minimum lhs
  partial_fixpoint

  def Parser.primary (t : Token) (logical : Bool) (spelling : String) : Parse Expr := do
    match spelling with
    | ".." => do
      unless logical do syntaxError t "expected an expression"
      discard take
      let zero ← peek
      expect "0"
      pure (.unary t (.literal zero 0))
    | "if" => do
      unless logical do syntaxError t "expected an expression"
      discard take
      let test ← expression
      expect "then"
      let yes ← expression
      expect "else"
      pure (.call {t with text := "if word"} #[test,yes,← expression])
    | "!" | "-" | "~" => do discard take; pure (.unary t (← expression 12))
    | "match" => do
      if logical then parseError t "S_UNSUPPORTED" "scalar match values require ordinary Source expressions"
      discard take
      let value ← expression
      let arms ← Parser.matchArms fun tag names arrow => do
        let arm ← expression
        expect ";"
        return (tag,names,arrow,arm)
      pure (.matchValue t value arms)
    | "await" => do discard take; pure (.awaitTask t (← expression 12))
    | "spawn" => do discard take; let group ← identifier; pure (.spawn group (← block))
    | "true" | "false" => do discard take; pure (.boolean t.toSite (t.text == "true"))
    | "(" => do discard take; let e ← expression; expect ")"; pure e
    | "." => do
      unless logical do syntaxError t "expected an expression"
      discard take
      expect "("
      return .call t (← Parser.arguments (Parser.argument logical))
    | _ => do
      if logical && t.text.startsWith "\"" then discard take; pure (.name t)
      else if t.isDecimal then discard take; pure (.name t)
      else if t.text.front.isDigit then discard take; pure (.literal t (← number t))
      else
        let root ← Parser.applicationName (← identifier)
        let mut fields := #[]
        while ← accept "." do fields := fields.push (← Parser.applicationName (← identifier))
        if ← accept "(" then
          let name := callName root fields
          Parser.recordCall name
          return .call name (← Parser.arguments (Parser.argument logical))
        else pure ((← get).fieldExpr root fields)
  partial_fixpoint

  def Parser.argument (logical : Bool) : Parse Expr := do
    if logical && (← peekAt 1).text == ":" then
      let label ← Parser.fieldLabel
      let colon ← take
      return .binary colon (.name label) (← expression)
    unless logical && (← peek).text == ".." do return ← expression
    let gap ← take
    let next ← peek
    if next.text == ")" || next.text == "," then return .name gap
    if Identifier.valid next.text && !["true","false"].contains next.text then
      return ← Parser.projectedArgument gap
    let negative ← accept "-"
    let t ← peek
    unless t.text.front.isDigit || (!negative && (t.text == "true" || t.text == "false")) do
      syntaxError t "expected a scalar literal after '..'"
    let value ← Parser.primary t logical t.text
    return .unary gap (if negative then .unary next value else value)
  partial_fixpoint

  def Parser.postfix (logical : Bool) (first : Expr) : Parse Expr := do
    let mut lhs := first
    repeat
      let next ← peek
      if next.text == "." then
        discard take
        lhs ← Parser.selectMember lhs (← identifier) logical (Parser.argument logical)
      else if next.text == "[" then
        discard take
        if let some dots ← Parser.windowPrefix? logical then
          let count ← if (← peek).text == "]" then pure (.name dots) else expression
          lhs := .window lhs next.toSite (.literal dots 0) count
        else if logical && (← peek).text == "@" then
          let marker ← take
          lhs := .index lhs next.toSite (.unary marker (← expression))
        else
          let first ← expression
          if let some dots ← Parser.windowPrefix? logical then
            let stop ← if (← peek).text == "]" then pure (.name dots) else expression
            lhs := .window lhs next.toSite first (.windowEnd dots stop)
          else if ← accept (if logical then "," else "..") then
            lhs := .window lhs next.toSite first (← expression)
          else lhs := .index lhs next.toSite first
        expect "]"
      else if next.text == "?" then lhs := .propagate (← take) lhs
      else break
    return lhs
  partial_fixpoint

  def Parser.operators (logical : Bool) (minimum : Nat) (lhs : Expr)
      (comparisons : Array Nat := #[]) : Parse Expr := do
    let op ← peek
    let membership := logical && op.text == "in"
    let power := if membership then 4 else Parser.power op.text
    if power < minimum then return lhs
    let compare := power == 3 || power == 4
    if compare && comparisons.contains power then
      syntaxError op "comparison operators require explicit grouping"
    let comparisons := if compare then comparisons.push power else comparisons
    discard take
    let next ← if membership then Parser.membership op lhs
      else do pure (.binary op lhs (← expression (power+1)))
    Parser.operators logical minimum next comparisons
  partial_fixpoint

  def Parser.membership (op : Token) (lhs : Expr) : Parse Expr := do
    if (← peek).text.startsWith "\"" then
      return .call {op with text := "in bytes"} #[lhs,.name (← take)]
    if ← accept "[" then
      let mut args := #[lhs]
      unless ← accept "]" do
        repeat
          args := args.push (← Parser.setMember (← take))
          if ← accept "]" then break
          expect ","
      return .call {op with text := "in []"} args
    let low ← expression 5
    let inclusive ← accept "..="
    unless inclusive do expect ".."
    let high ← expression 5
    return .call {op with text := if inclusive then "in ..=" else "in .."} #[lhs,low,high]
  partial_fixpoint

  def block : Parse (Array Stmt) := Parser.braces statement
  partial_fixpoint

  def statement : Parse Stmt := do
    let t ← peek
    let stmt ← statementFrom t
    if (← get).recordHeads then
      modify fun c => {c with statementHeads := c.statementHeads.insert (stmt.site.line,stmt.site.column) t}
    return stmt
  partial_fixpoint

  def statementFrom (t : Token) : Parse Stmt := do
    match t.text with
    | "return" =>
      discard take
      if ← accept ";" then return .ret t.toSite none
      if (← peek).text == "match" then
        let matched ← take
        let value ← expression
        let arms ← Parser.matchArms fun tag payload arrow => do
          let result ← expression
          expect ";"
          -- Custody facts are keyed by statement site. Each arm needs its own
          -- authored site rather than sharing the outer return marker.
          if (← get).recordHeads then
            modify fun c => {c with statementHeads := c.statementHeads.insert (arrow.line,arrow.column) arrow}
          return (tag,payload,#[Stmt.ret arrow.toSite (some result)])
        expect ";"
        -- statement records the outer return head for this actual match site.
        return .matchValue matched value arms
      let e ← expression; expect ";"; return .ret t.toSite (some e)
    | "if" =>
      discard take
      let cond ← expression
      let yes ← block
      let mut no := #[]
      if ← accept "else" then
        if (← peek).text == "if" then
          no := #[← statement]
        else no ← block
      return .branch cond yes no
    | "while" =>
      discard take; let e ← expression; return .loop e (← block)
    | "for" =>
      discard take
      let n ← identifier
      expect "in"
      discard <| accept "0"
      expect ".."
      let bound ← expression; return .count n bound (← block)
    | "break" | "continue" => discard take; expect ";"; return .transfer t
    | "view" =>
      discard take; let n ← identifier; expect ":="
      let e ← expression; expect ";"; return .capture n e
    | "scope" =>
      discard take; let n ← identifier; return .taskScope n (← block)
    | "using" =>
      discard take; let policy ← take
      unless ["keep","replace"].contains policy.text do parseError policy "S_SCOPE" "failure scope requires an explicit keep or replace policy"
      let n ← identifier; expect ":="; let e ← expression; expect ";"
      unless e matches .call .. do
        liftM <| failAt (← get).path e.site "S_SCOPE" "failure scope requires a direct owner acquisition without postfix propagation"
      return .usingOwner policy n e
    | "match" =>
      discard take
      let e ← expression
      let arms ← Parser.matchArms fun tag payload _ => do
        let body ← if (← peek).text == "{" then block else do
          unless (← peek).text == "return" do
            syntaxError (← peek) "expected a block or explicit return after '=>'"
          -- The omitted braces still introduce the same logical arm scope.
          let terminal ← statement
          pure #[terminal]
        return (tag,payload,body)
      return .matchValue t e arms
    | "(" =>
      discard take
      let mut names := #[← identifier]
      unless ← accept "," do syntaxError (← peek) "record bindings require a comma, including a singleton"
      while (← peek).text != ")" do
        names := names.push (← identifier)
        unless ← accept "," do break
      expect ")"; expect ":="; let e ← expression; expect ";"; return .unpack t names e
    | _ =>
      if reserved t.text || t.text == "{" then parseError t "S_UNSUPPORTED" "statement is outside scalar-0"
      let name ← identifier
      if ← accept "[" then
        let idx ← expression; expect "]"; expect "="
        let e ← expression; expect ";"; return .store name idx e
      if ← accept "." then
        let field ← identifier
        if (← peek).text == "." then parseError (← peek) "S_UNSUPPORTED" "field replacement accepts one declared field"
        let op ← Parser.assignmentOp true
        let e ← expression
        expect ";"
        return .assignField name field (Parser.updated op (.field (.name name) field) e)
      if (← peek).text == "(" then
        let names ← Parser.patternPayloads; expect ":="; let e ← expression; expect "else"
        return .patternBind name names e (← block)
      let ty ← if ← accept ":" then do
        let first ← peek; let annotation ← typeRef; pure <| some {first with text := annotation.spelling}
        else pure none
      if ← accept ":=" then
        let e ← expression
        if ty.isNone then
          if ← accept "else" then return .patternBind name #[] e (← block)
        expect ";"
        return .bind name ty e
      if ty.isSome then syntaxError name "type annotation requires a binding"
      let op ← Parser.assignmentOp false
      let e ← expression
      expect ";"
      return .assign name (Parser.updated op (.name name) e)
  partial_fixpoint
end

def parseBody (path source : String) (line : Nat) (collect := false) : Except String (Array Stmt × List String) := do
  let run : Parse (Array Stmt) := do let b ← block; expect "<eof>"; return b
  let (body,c) ← Pass.finish run {path,tokens := ← lex path source line,
                                   collectedCalls := if collect then some [] else none}
  return (body,c.collectedCalls.getD [])

end Vive.Surface
