-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import Std

namespace Vive.Surface

structure Site where
  line : Nat
  column : Nat
  /-- Distinguishes generated siblings that share the same authored location. -/
  ordinal : Nat := 0
  deriving Inhabited, Repr

def Site.atPosition (line column : Nat) : Site := {line,column}

structure Token extends Site where
  text : String
  /-- Resolver preserves a bare constructor spelling when qualifying a call. -/
  constructorName : Option String := none
  deriving Inhabited, Repr

def Site.token (s : Site) (text : String) : Token := {s with text}

def Token.tagName (t : Token) := t.constructorName.getD t.text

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
    | literal (site : Site) (value : Nat)
    | boolean (site : Site) (value : Bool)
    | name (token : Token)
    | unary (op : Token) (arg : Expr)
    | binary (op : Token) (lhs rhs : Expr)
    | call (name : Token) (args : Array Expr)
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

def Expr.site : Expr → Site
  | .literal s _ | .boolean s _ | .index _ s _ | .window _ s .. => s
  | .name t | .unary t _ | .binary t .. | .call t _ | .field _ t |
    .propagate t _ | .spawn t _ | .awaitTask t _ => t.toSite

def Stmt.site : Stmt → Site
  | .ret s _ => s
  | .branch e .. | .loop e _ => e.site
  | .bind t .. | .assign t _ | .store t .. | .count t .. | .transfer t | .matchValue t .. |
    .patternBind t .. | .unpack t .. | .assignField t .. | .capture t _ | .taskScope t _ |
    .usingOwner t .. => t.toSite

def failAt (path : String) (site : Site) (code message : String) : Except String α :=
  .error s!"{path}:{site.line}:{site.column}: {code}: {message}"

private def isNameStart (c : Char) := c.isAlpha || c == '_'
private def isNamePart (c : Char) := isNameStart c || c.isDigit

private def hexDigit (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def numeralEnd (source : String) (digit : Char → Bool) (start : String.Pos) : String.Pos := Id.run do
  let mut pos := start
  while !source.atEnd pos do
    if digit (source.get pos) then pos := source.next pos
    else if source.get pos == '_' && digit (source.get (source.next pos)) then pos := source.next (source.next pos)
    else break
  return pos

/-- One scan per body. Offsets address its UTF-8 buffer; locations refer to the authored file. -/
def lex (path source : String) (firstLine : Nat) (moduleLimits : Bool := false) : Except String (Array Token) := do
  if moduleLimits && source.utf8ByteSize > 65536 then failAt path (Site.atPosition firstLine 1) "S_LIMIT" "source exceeds the 64 KiB development budget"
  let mut pos : String.Pos := 0
  let mut line := firstLine
  let mut column := 1
  let mut result := #[]
  while !source.atEnd pos do
    let start := pos
    let site : Site := (Site.atPosition line column)
    let c := source.get pos
    pos := source.next pos
    let d := source.get pos
    if c.isWhitespace then
      if c == '\n' then line := line+1; column := 1 else column := column+1
      continue
    if c == '/' && d == '/' then
      while !source.atEnd pos && source.get pos != '\n' do pos := source.next pos
      column := column + (source.extract start pos).length
      continue
    if c == '/' && d == '*' then
      pos := source.next pos
      column := column+2
      let mut closed := false
      while !source.atEnd pos do
        let cc := source.get pos
        pos := source.next pos
        if cc == '*' && source.get pos == '/' then
          pos := source.next pos; column := column+2; closed := true; break
        if cc == '\n' then line := line+1; column := 1 else column := column+1
      unless closed do failAt path site "S_SYNTAX" "unterminated block comment"
      continue
    if c.isDigit then
      if c == '0' && d == 'x' && hexDigit (source.get (source.next pos)) then
        pos := numeralEnd source hexDigit (source.next pos)
      else pos := numeralEnd source Char.isDigit pos
    else if isNameStart c then
      while !source.atEnd pos && isNamePart (source.get pos) do pos := source.next pos
    else if ("+-*".contains c && d == '%') || ("=:!<>".contains c && d == '=') ||
         ("<>|&.".contains c && d == c) || (c == '-' && d == '>') || (c == '=' && d == '>') then
      pos := source.next pos
    else unless "{}();,:.+*<>=!?/%&|^[]-".contains c do
      failAt path site "S_SYNTAX" s!"unexpected character '{c}'"
    column := column+(pos.byteIdx-start.byteIdx)
    result := result.push {site with text := source.extract start pos}
    if moduleLimits && result.size > 8192 then failAt path site "S_LIMIT" "token budget exceeded"
  return result.push ((Site.atPosition line column).token "<eof>")

abbrev StatementHeads := Std.HashMap (Nat × Nat) Token

structure Cursor where
  path : String
  tokens : Array Token
  pos : Nat := 0
  moduleLimits : Bool := false
  statementHeads : StatementHeads := {}
  blockDepth : Nat := 0
  deriving Inhabited

abbrev Parse := StateT Cursor (Except String)

def peekAt (n : Nat := 0) : Parse Token := do
  let c ← get
  return (c.tokens[c.pos+n]?).getD c.tokens.back!

def peek : Parse Token := peekAt 0
def take : Parse Token := do let t ← peek; modify fun s => {s with pos := s.pos+1}; return t
def accept (spelling : String) : Parse Bool := do
  if (← peek).text != spelling then return false
  discard take; return true

def parseError (t : Token) (code msg : String) : Parse α := do
  liftM <| failAt (← get).path t.toSite code msg

def syntaxError (t : Token) (msg : String) : Parse α := parseError t "S_SYNTAX" msg

def expect (spelling : String) : Parse Unit := do
  unless ← accept spelling do syntaxError (← peek) s!"expected {spelling}, found {(← peek).text}"

def reserved (name : String) : Bool :=
  ["module","import","pub","domain","sum","resource","type","record","interface",
      "impl","const","view","edit","take","using","return","if","else","while","for","parallel","in","match",
      "scope","break","continue","unsafe","spawn","await","true","false"].contains name

def validName (name : String) : Bool := Identifier.valid name && !reserved name

def identifier : Parse Token := do
  let t ← take
  unless validName t.text do
    syntaxError t s!"expected an identifier, found '{t.text}'"
  return t

def reference : Parse Token := do
  let start ← identifier
  let mut name := start.text
  while ← accept "." do name := name ++ "." ++ (← identifier).text
  return {start with text := name}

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

private def precedence : String → Nat
  | "||" => 1 | "&&" => 2 | "==" | "!=" => 3 | "<" | "<=" | ">" | ">=" => 4
  | "|" => 6 | "^" => 7 | "&" => 8 | "<<" | ">>" => 9
  | "+" | "-" | "+%" | "-%" => 10 | "*" | "/" | "%" | "*%" => 11 | _ => 0

def number (t : Token) : Parse Nat := do
  let raw := t.text
  if (← get).moduleLimits && raw.length > 64 then parseError t "S_LIMIT" "integer literal exceeds the development parsing budget"
  if raw.endsWith "_" || (raw.splitOn "__").length > 1 || raw.startsWith "0x_" then syntaxError t "invalid numeric literal"
  let value := raw.replace "_" ""
  let some n := (if value.startsWith "0x" then Lean.Syntax.decodeNatLitVal? value else value.toNat?)
    | syntaxError t "invalid numeric literal"
  return n

private def patternPayloads : Parse (Array Token) := do
  unless ← accept "(" do return #[]
  if (← peek).text == ")" then syntaxError (← peek) "nullary patterns use the bare alternative name, without parentheses"
  let mut names := #[← identifier]
  while ← accept "," do names := names.push (← identifier)
  expect ")"
  return names

/-- A call's located token covers its complete, possibly qualified callee name. -/
def callName (root : Token) (fields : Array Token) : Token :=
  if fields.isEmpty then root else {root with text := String.intercalate "." (root.text :: fields.toList.map (·.text))}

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

private def closeBlock (opening : Token) : Parse Bool := do
  let t ← peek
  if ["<eof>","module","import","pub","domain","sum","resource"].contains t.text ||
      (t.text == "core" && (← peekAt 1).text == "{") then
    let where_ := if t.text == "<eof>" then "end of input" else "'" ++ t.text ++ "'"
    syntaxError t s!"expected '}}' before {where_} (block opened at {opening.line}:{opening.column})"
  accept "}"

private def checkDepth (depth budget : Nat) (what : String) : Parse Unit := do
  if (← get).moduleLimits && depth > budget then parseError (← peek) "S_LIMIT" (what ++ " nesting budget exceeded")

mutual
  partial def expression (minimum : Nat := 1) (depth : Nat := 0) : Parse Expr := do
    checkDepth depth 48 "expression"
    let t ← peek
    let first : Expr ← match t.text with
      | "!" | "-" => do discard take; pure (.unary t (← expression 12 (depth+1)))
      | "await" => do discard take; pure (.awaitTask t (← expression 12 (depth+1)))
      | "spawn" => do discard take; let group ← identifier; pure (.spawn group (← block ((← get).blockDepth+1)))
      | "true" | "false" => do discard take; pure (.boolean t.toSite (t.text == "true"))
      | "(" => do discard take; let e ← expression 1 (depth+1); expect ")"; pure e
      | _ => do
        if t.text.front.isDigit then discard take; pure (.literal t.toSite (← number t))
        else
          let root ← identifier
          let mut fields := #[]
          while ← accept "." do fields := fields.push (← identifier)
          if ← accept "(" then
            let name := callName root fields
            let mut args := #[]
            unless ← accept ")" do
              repeat
                args := args.push (← expression 1 (depth+1))
                unless ← accept "," do break
              expect ")"
            pure (.call name args)
          else pure (fields.foldl .field (.name root))
    let mut lhs := first
    repeat
      let next ← peek
      if ← accept "." then lhs := .field lhs (← identifier)
      else if ← accept "[" then
        let first ← expression 1 (depth+1)
        if ← accept ".." then
          lhs := .window lhs next.toSite first (← expression 1 (depth+1))
          expect "]"
          break
        lhs := .index lhs next.toSite first
        expect "]"
      else break
    while (← peek).text == "?" do lhs := .propagate (← take) lhs
    let mut comparisons := #[]
    repeat
      let op ← peek
      let power := precedence op.text
      if power < minimum then break
      if power == 3 || power == 4 then
        if comparisons.contains power then syntaxError op "comparison operators require explicit grouping"
        comparisons := comparisons.push power
      discard take
      lhs := .binary op lhs (← expression (power+1) (depth+1))
    return lhs

  partial def block (depth : Nat := 1) : Parse (Array Stmt) := do
    let opening ← peek
    checkDepth depth 32 "block"
    expect "{"
    let parent := (← get).blockDepth
    modify fun c => {c with blockDepth := depth}
    let mut stmts := #[]
    while !(← closeBlock opening) do stmts := stmts.push (← statement depth)
    modify fun c => {c with blockDepth := parent}
    return stmts

  partial def statement (depth : Nat := 1) : Parse Stmt := do
    let t ← peek
    let stmt ← statementFrom t depth
    if (← get).moduleLimits then
      modify fun c => {c with statementHeads := c.statementHeads.insert (stmt.site.line,stmt.site.column) t}
    return stmt

  partial def statementFrom (t : Token) (depth : Nat) : Parse Stmt := do
    match t.text with
    | "return" =>
      discard take
      if ← accept ";" then return .ret t.toSite none
      let e ← expression; expect ";"; return .ret t.toSite (some e)
    | "if" =>
      discard take
      let cond ← expression
      let yes ← block (depth+1)
      let mut no := #[]
      if ← accept "else" then
        if (← peek).text == "if" then
          checkDepth (depth+1) 32 "conditional"
          no := #[← statement (depth+1)]
        else no ← block (depth+1)
      return .branch cond yes no
    | "while" =>
      discard take; let e ← expression; return .loop e (← block (depth+1))
    | "for" =>
      discard take; let n ← identifier; expect "in"; expect "0"; expect ".."
      let bound ← expression; return .count n bound (← block (depth+1))
    | "break" | "continue" => discard take; expect ";"; return .transfer t
    | "view" =>
      discard take; let n ← identifier; expect ":="
      let e ← expression; expect ";"; return .capture n e
    | "scope" =>
      discard take; let n ← identifier; return .taskScope n (← block (depth+1))
    | "using" =>
      discard take; let policy ← take
      unless ["keep","replace"].contains policy.text do parseError policy "S_SCOPE" "failure scope requires an explicit keep or replace policy"
      let n ← identifier; expect ":="; let e ← expression; expect ";"
      unless e matches .call .. do
        liftM <| failAt (← get).path e.site "S_SCOPE" "failure scope requires a direct owner acquisition without postfix propagation"
      return .usingOwner policy n e
    | "match" =>
      discard take; let e ← expression; let opening ← peek; expect "{"
      let mut arms := #[]
      while !(← closeBlock opening) do
        let tag ← identifier; let payload ← patternPayloads; expect "=>"
        arms := arms.push (tag,payload,← block (depth+1))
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
        unless ← accept "=" do parseError (← peek) "S_UNSUPPORTED" "dotted statement is outside field replacement"
        let e ← expression; expect ";"; return .assignField name field e
      if (← peek).text == "(" then
        let names ← patternPayloads; expect ":="; let e ← expression; expect "else"
        return .patternBind name names e (← block (depth+1))
      let ty ← if ← accept ":" then do
        let first ← peek; let annotation ← typeRef; pure <| some {first with text := annotation.spelling}
        else pure none
      let binding ← accept ":="
      unless binding do
        if ty.isSome then syntaxError name "type annotation requires a binding"
        expect "="
      let e ← expression
      if binding && ty.isNone && (← accept "else") then return .patternBind name #[] e (← block (depth+1))
      expect ";"; return if binding then .bind name ty e else .assign name e
end

def parseBody (path source : String) (line : Nat) : Except String (Array Stmt) := do
  let run : Parse (Array Stmt) := do let b ← block; expect "<eof>"; return b
  return (← run.run {path,tokens := ← lex path source line}).1

end Vive.Surface
