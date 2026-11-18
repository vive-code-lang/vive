-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Pass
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

def Expr.site : Expr → Site
  | .literal s _ | .boolean s _ | .index _ s _ | .window _ s .. => s
  | .name t | .unary t _ | .binary t .. | .call t _ | .field _ t |
    .propagate t _ | .spawn t _ | .awaitTask t _ | .matchValue t .. => t.toSite

def Stmt.site : Stmt → Site
  | .ret s _ => s
  | .branch e .. | .loop e _ => e.site
  | .bind t .. | .assign t _ | .store t .. | .count t .. | .transfer t | .matchValue t .. |
    .patternBind t .. | .unpack t .. | .assignField t .. | .capture t _ | .taskScope t _ |
    .usingOwner t .. => t.toSite

def failAt (path : String) (site : Site) (code message : String) : Except String α :=
  .error s!"{path}:{site.line}:{site.column}: {code}: {message}"

/-- At end of input, zero cannot extend an ASCII token. Decode UTF-8 only for
    comment columns and diagnostics, where source characters matter. -/
@[inline] private def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUtf8Byte i h else 0

@[inline] private def ascii (c : Char) := c.toNat.toUInt8
@[inline] private def letter (b : UInt8) := (ascii 'A' ≤ b && b ≤ ascii 'Z') || (ascii 'a' ≤ b && b ≤ ascii 'z') || b == ascii '_'
@[inline] private def digit (b : UInt8) := ascii '0' ≤ b && b ≤ ascii '9'
@[inline] private def hexDigit (b : UInt8) := digit b || (ascii 'A' ≤ b && b ≤ ascii 'F') || (ascii 'a' ≤ b && b ≤ ascii 'f')

/-- Single-character punctuation and its legal continuations, indexed by the
    first ASCII byte. Every occurrence shares its punctuation spelling. -/
private def symbols : Array (String × List (UInt8 × String)) := Id.run do
  let mut table := Array.replicate 128 ("",[])
  for c in "{}();,:.+*<>=!?/%&|^[]-".toList do
    table := table.set! c.toNat (String.singleton c,[])
  for s in ["+%","-%","*%","==",":=","!=","<=",">=","<<",">>","||","&&","..","->","=>"] do
    table := table.modify s.front.toNat fun (one,more) => (one,(byteAt s 1,s)::more)
  return table

private partial def nameEnd (s : String) (i : Nat) : Nat :=
  let c := byteAt s i
  if letter c || digit c then nameEnd s (i+1) else i

private def numericDigit (c : Char) (hex : Bool) :=
  c.isDigit || (hex && (('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')))

private partial def numberEnd (s : String) (hex : Bool) (i : Nat) : Nat :=
  if h : i < s.utf8ByteSize then
    let c := s.getUtf8Byte i h
    if digit c || (hex && hexDigit c) then numberEnd s hex (i+1)
    else if c == ascii '_' && numericDigit (s.get ⟨i+1⟩) hex then numberEnd s hex (i+2)
    else i
  else i

private partial def scanTokens (source path : String) (moduleLimits physical : Bool)
    (pos line column : Nat) (out : Array Token) : Except String (Array Token) :=
  let site := Site.atPosition line column
  if h : pos < source.utf8ByteSize then
    let b := source.getUtf8Byte pos h
    let next := pos+1
    if b == ascii '\n' then scanTokens source path moduleLimits physical next (line+1) 1 out
    else if b == ascii ' ' || b == ascii '\t' || b == ascii '\r' then scanTokens source path moduleLimits physical next line (column+1) out
    else if (physical && b == ascii '#') || (b == ascii '/' && byteAt source next == ascii '/') then
      let rec skip (i col : Nat) : Nat × Nat :=
        if i < source.utf8ByteSize && byteAt source i != ascii '\n' then skip (source.next ⟨i⟩).byteIdx (col+1)
        else (i,col)
      let (i,col) := skip next (column+1)
      scanTokens source path moduleLimits physical i line col out
    else if b == ascii '/' && byteAt source next == ascii '*' then
      let rec skipBlock (i l col : Nat) : Except String (Array Token) :=
        if h : i < source.utf8ByteSize then
          let c := source.getUtf8Byte i h
          if c == ascii '*' && byteAt source (i+1) == ascii '/' then
            scanTokens source path moduleLimits physical (i+2) l (col+2) out
          else if c == ascii '\n' then skipBlock (i+1) (l+1) 1
          else skipBlock (source.next ⟨i⟩).byteIdx l (col+1)
        else failAt path site "S_SYNTAX" "unterminated block comment"
      skipBlock (next+1) line (column+2)
    else if physical && (b == ascii '"' || b == ascii '`') then
      let rec quoted (i col : Nat) (escaped : Bool) : Except String (Array Token) := do
        if i >= source.utf8ByteSize || byteAt source i == ascii '\n' then
          failAt path site "S_SYNTAX" "unterminated quoted operand"
        let c := byteAt source i
        let after := (source.next ⟨i⟩).byteIdx
        if c == b && !escaped then
          let word := source.extract ⟨pos⟩ ⟨after⟩
          scanTokens source path moduleLimits physical after line (col+1) (out.push (site.token word))
        else quoted after (col+1) (!escaped && c == ascii '\\')
      quoted next (column+1) false
    else
      let (stop,spelling) := if letter b then
        let stop := nameEnd source next
        (stop,source.extract ⟨pos⟩ ⟨stop⟩)
      else if digit b then
        let hex := b == ascii '0' && byteAt source next == ascii 'x' && numericDigit (source.get ⟨next+1⟩) true
        let stop := numberEnd source hex (if hex then next+1 else next)
        (stop,source.extract ⟨pos⟩ ⟨stop⟩)
      else
        if physical && (b == ascii '@' || b == ascii '$' || b == ascii '~') then
          (next,source.extract ⟨pos⟩ ⟨next⟩)
        else
          let (one,more) := symbols[b.toNat]?.getD ("",[])
          match more.find? (·.1 == byteAt source next) with
          | some (_,two) => (next+1,two)
          | none => (next,one)
      if spelling.isEmpty then failAt path site "S_SYNTAX" s!"unexpected character '{source.get ⟨pos⟩}'"
      else if moduleLimits && out.size == 8192 then failAt path site "S_LIMIT" "token budget exceeded"
      else scanTokens source path moduleLimits physical stop line (column+(stop-pos)) (out.push (site.token spelling))
  else .ok (out.push (site.token "<eof>"))

def lex (path source : String) (firstLine : Nat) (moduleLimits : Bool := false) : Except String (Array Token) := do
  if moduleLimits && source.utf8ByteSize > 65536 then failAt path (Site.atPosition firstLine 1) "S_LIMIT" "source exceeds the 64 KiB development budget"
  scanTokens source path moduleLimits false 0 firstLine 1 #[]

def lexMixed (path source : String) (firstLine : Nat) (moduleLimits := false) := do
  if moduleLimits && source.utf8ByteSize > 65536 then failAt path (Site.atPosition firstLine 1) "S_LIMIT" "source exceeds the 64 KiB development budget"
  scanTokens source path moduleLimits true 0 firstLine 1 #[]

def lexFrame (path source : String) (firstLine : Nat) := lexMixed path source firstLine

abbrev StatementHeads := Std.HashMap (Nat × Nat) Token

structure Cursor where
  path : String
  tokens : Array Token
  pos : Nat := 0
  moduleLimits : Bool := false
  statementHeads : StatementHeads := {}
  placeNames : Std.HashSet String := {}
  procedureNames : Std.HashSet String := {}
  collectedCalls : Option (List String) := none
  logicalFrame : Bool := false
  blockDepth : Nat := 0
  deriving Inhabited

def Cursor.hasPlace (c : Cursor) (name : String) :=
  c.placeNames.contains name || c.procedureNames.contains name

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

def identifier : Parse Token := do
  let t ← take
  unless validName t.text || (← get).hasPlace t.text do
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

private def precedence (s : String) : Nat :=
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

/-- Numeric tokens are ASCII. Accumulate directly while checking separators so
    invalid tokens consumed by declarations still produce a located diagnostic. -/
def number (t : Token) : Parse Nat := do
  let raw := t.text
  if (← get).moduleLimits && raw.length > 64 then parseError t "S_LIMIT" "integer literal exceeds the development parsing budget"
  let hex := raw.startsWith "0x"
  let rec readDigits (i n : Nat) (needsDigit : Bool) : Option Nat :=
    if h : i < raw.utf8ByteSize then
      let c := raw.getUtf8Byte i h
      if c == ascii '_' && !needsDigit then readDigits (i+1) n true
      else if digit c then readDigits (i+1) (n*(if hex then 16 else 10) + (c-ascii '0').toNat) false
      else if hex && hexDigit c then readDigits (i+1) (n*16 + ((c ||| 32).toNat - 'a'.toNat + 10)) false
      else none
    else if needsDigit then none else some n
  let some n := readDigits (if hex then 2 else 0) 0 true | syntaxError t "invalid numeric literal"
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

/-- Angle brackets introduce call type arguments only when the balanced
    closing bracket is followed by an argument list. Otherwise < is comparison. -/
private def applicationName (root : Token) : Parse Token := do
  let c ← get
  if !c.logicalFrame || (← peek).text != "<" then return root
  let mut pos := c.pos
  let mut nesting := 0
  let mut parts := #[root.text]
  while pos < c.tokens.size do
    let x := c.tokens[pos]!.text
    if x == "<" then nesting := nesting+1
    else if x == ">" then nesting := nesting-1
    else if x == ">>" then nesting := nesting-2
    else if !Identifier.valid x && x != "," then return root
    parts := parts.push x
    pos := pos+1
    if nesting == 0 then
      if c.tokens[pos]?.any (·.text == "(") then
        set {c with pos}
        return {root with text := String.join parts.toList}
      return root
  return root

mutual
  partial def expression (minimum : Nat := 1) (depth : Nat := 0) : Parse Expr := do
    checkDepth depth 48 "expression"
    let t ← peek
    let c ← get
    let spelling := if c.hasPlace t.text then "" else t.text
    if c.logicalFrame && ["edit","move","&"].contains spelling && (← peekAt 1).text != "(" then
      discard take
      return .unary t (← expression 12 (depth+1))
    let first : Expr ← match spelling with
      | "if" => do
        unless c.logicalFrame do syntaxError t "expected an expression"
        discard take
        let test ← expression 1 (depth+1)
        expect "then"
        let yes ← expression 1 (depth+1)
        expect "else"
        pure (.call {t with text := "if word"} #[test,yes,← expression 1 (depth+1)])
      | "!" | "-" => do discard take; pure (.unary t (← expression 12 (depth+1)))
      | "match" => do
        if c.logicalFrame then parseError t "S_UNSUPPORTED" "scalar match values require ordinary Source expressions"
        discard take
        let value ← expression 1 (depth+1)
        let opening ← peek
        expect "{"
        let mut arms := #[]
        while !(← closeBlock opening) do
          let tag ← identifier
          let names ← patternPayloads
          let arrow ← take
          unless arrow.text == "=>" do syntaxError arrow "expected '=>'"
          let armDepth := c.blockDepth+1
          checkDepth armDepth 32 "block"
          let parent := (← get).blockDepth
          modify fun state => {state with blockDepth := armDepth}
          let arm ← expression 1 (depth+1)
          expect ";"
          modify fun state => {state with blockDepth := parent}
          arms := arms.push (tag,names,arrow,arm)
        pure (.matchValue t value arms)
      | "await" => do discard take; pure (.awaitTask t (← expression 12 (depth+1)))
      | "spawn" => do discard take; let group ← identifier; pure (.spawn group (← block ((← get).blockDepth+1)))
      | "true" | "false" => do discard take; pure (.boolean t.toSite (t.text == "true"))
      | "(" => do discard take; let e ← expression 1 (depth+1); expect ")"; pure e
      | _ => do
        if c.logicalFrame && t.text.startsWith "\"" then discard take; pure (.name t)
        else if t.text.front.isDigit then discard take; pure (.literal t.toSite (← number t))
        else
          let root ← applicationName (← identifier)
          let mut fields := #[]
          while ← accept "." do fields := fields.push (← identifier)
          if ← accept "(" then
            let name := callName root fields
            if let some calls := (← get).collectedCalls then
              modify fun st => {st with collectedCalls := some (name.text :: calls)}
            let mut args := #[]
            unless ← accept ")" do
              repeat
                let arg ← if c.logicalFrame && (← peek).text == ".." then
                    pure (Expr.name (← take))
                  else expression 1 (depth+1)
                args := args.push arg
                unless ← accept "," do break
              expect ")"
            pure (.call name args)
          else pure (fields.foldl .field (.name root))
    let mut lhs := first
    repeat
      let next ← peek
      if next.text == "." then discard take; lhs := .field lhs (← identifier)
      else if next.text == "[" then
        discard take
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
      if c.logicalFrame && op.text == "in" && minimum <= 4 then
        if comparisons.contains 4 then syntaxError op "comparison operators require explicit grouping"
        comparisons := comparisons.push 4
        discard take
        if (← peek).text.startsWith "\"" then
          lhs := .call {op with text := "in bytes"} #[lhs,.name (← take)]
        else if ← accept "[" then
          let mut args := #[lhs]
          unless ← accept "]" do
            repeat
              let literal ← take
              unless literal.text.front.isDigit do syntaxError literal "expected a literal set member"
              args := args.push (.literal literal.toSite (← number literal))
              if ← accept "]" then break
              expect ","
          lhs := .call {op with text := "in []"} args
        else
          let low ← expression 5 (depth+1)
          expect ".."
          let high ← expression 5 (depth+1)
          lhs := .call {op with text := "in .."} #[lhs,low,high]
        continue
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
      if (← peek).text == "match" then
        let matched ← take
        let value ← expression
        let opening ← peek
        expect "{"
        let mut arms := #[]
        while !(← closeBlock opening) do
          let tag ← identifier
          let payload ← patternPayloads
          let arrow ← peek
          expect "=>"
          -- Omitted arm braces retain the ordinary match's logical scope.
          checkDepth (depth+1) 32 "block"
          let parent := (← get).blockDepth
          modify fun c => {c with blockDepth := depth+1}
          let result ← expression
          expect ";"
          modify fun c => {c with blockDepth := parent}
          -- Custody facts are keyed by statement site. Each arm needs its own
          -- authored site rather than sharing the outer return marker.
          if (← get).moduleLimits then
            modify fun c => {c with statementHeads := c.statementHeads.insert (arrow.line,arrow.column) arrow}
          arms := arms.push (tag,payload,#[.ret arrow.toSite (some result)])
        expect ";"
        -- statement records the outer return head for this actual match site.
        return .matchValue matched value arms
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
        let body ← if (← peek).text == "{" then block (depth+1) else do
          unless (← peek).text == "return" do
            syntaxError (← peek) "expected a block or explicit return after '=>'"
          -- The omitted braces still introduce the same logical arm scope.
          checkDepth (depth+1) 32 "block"
          let parent := (← get).blockDepth
          modify fun c => {c with blockDepth := depth+1}
          let terminal ← statement (depth+1)
          modify fun c => {c with blockDepth := parent}
          pure #[terminal]
        arms := arms.push (tag,payload,body)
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

def parseBody (path source : String) (line : Nat) (collect := false) : Except String (Array Stmt × List String) := do
  let run : Parse (Array Stmt) := do let b ← block; expect "<eof>"; return b
  let (body,c) ← Pass.finish run {path,tokens := ← lex path source line,
                                   collectedCalls := if collect then some [] else none}
  return (body,c.collectedCalls.getD [])

end Vive.Surface
