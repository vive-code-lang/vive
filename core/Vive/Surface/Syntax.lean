-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier
import Std

namespace Vive.Surface

structure Site where
  line : Nat
  column : Nat
  deriving Inhabited, Repr

structure Token extends Site where
  text : String
  deriving Inhabited, Repr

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
  deriving Inhabited, Repr

def Expr.site : Expr → Site
  | .literal s _ | .boolean s _ | .index _ s _ | .window _ s .. => s
  | .name t | .unary t _ | .binary t .. | .call t _ | .field _ t => t.toSite

inductive Stmt where
  | bind (name : Token) (annotation : Option Token) (value : Expr)
  | assign (name : Token) (value : Expr)
  | store (name : Token) (index value : Expr)
  | ret (s : Site) (value : Option Expr)
  | branch (condition : Expr) (yes no : Array Stmt)
  | loop (condition : Expr) (body : Array Stmt)
  | count (name : Token) (bound : Expr) (body : Array Stmt)
  | transfer (token : Token)
  deriving Inhabited, Repr

def failAt (path : String) (site : Site) (code message : String) : Except String α :=
  .error s!"{path}:{site.line}:{site.column}: {code}: {message}"

private def isNameStart (c : Char) := c.isAlpha || c == '_'
private def isNamePart (c : Char) := isNameStart c || c.isDigit

/-- One scan per body. Offsets address its UTF-8 buffer; locations refer to the authored file. -/
def lex (path source : String) (firstLine : Nat) : Except String (Array Token) := do
  let mut pos : String.Pos := 0
  let mut line := firstLine
  let mut column := 1
  let mut result := #[]
  while !source.atEnd pos do
    let start := pos
    let site : Site := ⟨line,column⟩
    let c := source.get pos
    pos := source.next pos
    let d := source.get pos
    if c.isWhitespace then
      if c == '\n' then line := line+1; column := 1 else column := column+1
      continue
    if c == '/' && d == '/' then
      while !source.atEnd pos && source.get pos != '\n' do pos := source.next pos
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
    if isNamePart c then
      while !source.atEnd pos && isNamePart (source.get pos) do pos := source.next pos
    else if ("+-*".contains c && d == '%') || ("=:!<>".contains c && d == '=') ||
         ("<>|&.".contains c && d == c) || (c == '-' && d == '>') then
      pos := source.next pos
    else unless "{}();,:.+*<>=!?/%&|^[]-".contains c do
      failAt path site "S_SYNTAX" s!"unexpected character '{c}'"
    column := column+(pos.byteIdx-start.byteIdx)
    result := result.push {site with text := source.extract start pos}
  return result.push ⟨⟨line,column⟩,"<eof>"⟩

structure Cursor where
  path : String
  tokens : Array Token
  pos : Nat := 0
  deriving Inhabited

abbrev Parse := StateT Cursor (Except String)

def peek : Parse Token := do let s ← get; return s.tokens[s.pos]!
def take : Parse Token := do let t ← peek; modify fun s => {s with pos := s.pos+1}; return t
def accept (spelling : String) : Parse Bool := do
  if (← peek).text != spelling then return false
  discard take; return true

def syntaxError (t : Token) (msg : String) : Parse α := do
  liftM <| failAt (← get).path t.toSite "S_SYNTAX" msg

def expect (spelling : String) : Parse Unit := do
  unless ← accept spelling do syntaxError (← peek) s!"expected '{spelling}'"

def validName (name : String) : Bool :=
  Identifier.valid name && !(["module","import","pub","domain","sum","resource","type","record","interface",
      "impl","const","view","edit","take","using","return","if","else","while","for","parallel","in","match",
      "scope","break","continue","unsafe","spawn","await","true","false"].contains name)

def identifier : Parse Token := do
  let t ← take
  unless validName t.text do
    syntaxError t s!"expected an identifier, found '{t.text}'"
  return t

private def precedence : String → Nat
  | "||" => 1 | "&&" => 2 | "==" | "!=" => 3 | "<" | "<=" | ">" | ">=" => 4
  | "|" => 6 | "^" => 7 | "&" => 8 | "<<" | ">>" => 9
  | "+" | "-" | "+%" | "-%" => 10 | "*" | "/" | "%" | "*%" => 11 | _ => 0

private def number (t : Token) : Parse Nat := do
  let raw := t.text
  if raw.endsWith "_" || (raw.splitOn "__").length > 1 || raw.startsWith "0x_" then syntaxError t "invalid numeric literal"
  let value := raw.replace "_" ""
  let some n := (if value.startsWith "0x" then Lean.Syntax.decodeNatLitVal? value else value.toNat?)
    | syntaxError t "invalid numeric literal"
  return n

partial def expression (minimum : Nat := 1) : Parse Expr := do
  let t ← peek
  let first : Expr ← match t.text with
    | "!" | "-" => do discard take; pure (.unary t (← expression 12))
    | "true" | "false" => do discard take; pure (.boolean t.toSite (t.text == "true"))
    | "(" => do discard take; let e ← expression; expect ")"; pure e
    | _ => do
      if t.text.front.isDigit then discard take; pure (.literal t.toSite (← number t))
      else
        let name ← identifier
        if ← accept "(" then
          let mut args := #[]
          unless ← accept ")" do
            repeat
              args := args.push (← expression)
              unless ← accept "," do break
            expect ")"
          pure (.call name args)
        else pure (.name name)
  let mut lhs := first
  repeat
    let next ← peek
    if ← accept "." then lhs := .field lhs (← identifier)
    else if ← accept "[" then
      let first ← expression
      if ← accept ".." then
        lhs := .window lhs next.toSite first (← expression)
      else lhs := .index lhs next.toSite first
      expect "]"
    else break
  let mut comparison := 0
  repeat
    let op ← peek
    let power := precedence op.text
    if power < minimum then break
    if power == 3 || power == 4 then
      if comparison == power then syntaxError op "comparison operators require explicit grouping"
      comparison := power
    discard take
    lhs := .binary op lhs (← expression (power+1))
  return lhs

mutual
  partial def block : Parse (Array Stmt) := do
    expect "{"
    let mut stmts := #[]
    while !(← accept "}") do stmts := stmts.push (← statement)
    return stmts

  partial def statement : Parse Stmt := do
    let t ← peek
    match t.text with
    | "return" =>
      discard take
      if ← accept ";" then return .ret t.toSite none
      let e ← expression; expect ";"; return .ret t.toSite (some e)
    | "if" =>
      discard take
      let condition ← expression
      let yes ← block
      let mut no := #[]
      if ← accept "else" then
        if (← peek).text == "if" then no := #[← statement] else no ← block
      return .branch condition yes no
    | "while" =>
      discard take; let e ← expression; return .loop e (← block)
    | "for" =>
      discard take; let n ← identifier; expect "in"; expect "0"; expect ".."
      let bound ← expression; return .count n bound (← block)
    | "break" | "continue" => discard take; expect ";"; return .transfer t
    | _ =>
      let name ← identifier
      if ← accept "[" then
        let index ← expression; expect "]"; expect "="
        let value ← expression; expect ";"; return .store name index value
      let ty ← if ← accept ":" then some <$> identifier else pure none
      let binding ← accept ":="
      unless binding do
        if ty.isSome then syntaxError name "a type annotation requires a binding"
        expect "="
      let value ← expression; expect ";"
      return if binding then .bind name ty value else .assign name value
end

def parseBody (path source : String) (line : Nat) : Except String (Array Stmt) := do
  let run : Parse (Array Stmt) := do let b ← block; expect "<eof>"; return b
  return (← run.run ⟨path,← lex path source line,0⟩).1

end Vive.Surface
