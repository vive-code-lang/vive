-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Surface

structure Site where
  line : Nat
  column : Nat
  /-- Distinguishes generated siblings that share the same authored location. -/
  ordinal : Nat := 0
  deriving Inhabited, Repr

def Site.atPosition (line column : Nat) : Site := {line,column}

/-- Name resolution retains an original spelling. Static expansion may
    instead need the private binding of an authored literal selector. -/
inductive TokenRole where
  | ordinary
  | spelling (name : String)
  | member (key : String)
  deriving Inhabited, Repr, DecidableEq

structure Token extends Site where
  text : String
  role : TokenRole := .ordinary
  /-- Width of the authored spelling before substitution. -/
  width : Nat := text.length
  deriving Inhabited, Repr

def Site.token (s : Site) (text : String) : Token := {s with text}

/-- Exclusive end of the authored spelling, in Unicode scalars. -/
def Token.endColumn (t : Token) := t.column + t.width

/-- One rewritten word spans its first and last authored spellings. -/
def Token.widthThrough (t last : Token) := last.endColumn - t.column

/-- Original bare spelling after call qualification or place projection. -/
@[inline] def Token.constructorName (t : Token) : Option String :=
  match t.role with
  | .spelling name => some name
  | _ => none

def Token.tagName (t : Token) := t.constructorName.getD t.text

def Token.isBase10 (t : Token) :=
  t.text.front.isDigit && !t.text.startsWith "0x"

def Token.isDecimal (t : Token) :=
  t.isBase10 && (t.text.contains '.' || t.text.contains 'e' || t.text.contains 'E')

def failAt (path : String) (site : Site) (code message : String) : Except String α :=
  .error s!"{path}:{site.line}:{site.column}: {code}: {message}"

namespace Lexer

/-- At end of input, zero cannot extend an ASCII token. Decode UTF-8 only for
    comment columns and diagnostics, where source characters matter. -/
@[inline] def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUtf8Byte i h else 0

@[inline] def ascii (c : Char) := c.toNat.toUInt8
@[inline] def letter (b : UInt8) := (ascii 'A' ≤ b && b ≤ ascii 'Z') || (ascii 'a' ≤ b && b ≤ ascii 'z') || b == ascii '_'
@[inline] def digit (b : UInt8) := ascii '0' ≤ b && b ≤ ascii '9'
@[inline] def hexDigit (b : UInt8) := digit b || (ascii 'A' ≤ b && b ≤ ascii 'F') || (ascii 'a' ≤ b && b ≤ ascii 'f')

/-- Single-character punctuation and its legal continuations, indexed by the
    first ASCII byte. Every occurrence shares its punctuation spelling. -/
def symbols : Array (String × List (UInt8 × String)) := Id.run do
  let mut table := Array.replicate 128 ("",[])
  for c in "{}();,:.+*<>=!?/%&|^[]-@~".toList do
    table := table.set! c.toNat (String.singleton c,[])
  for s in ["+%","-%","*%","==",":=","!=","<=",">=","<<",">>","||","&&","..","->","=>"] do
    table := table.modify s.front.toNat fun (one,more) => (one,(byteAt s 1,s)::more)
  return table

/-- A byte position strictly after the beginning of the current span.
    Its proof of progress is erased when the scanner runs. -/
abbrev Offset (start : Nat) := {i : Nat // start < i}

@[inline] def Offset.first (pos : Nat) : Offset pos :=
  ⟨pos+1, Nat.lt_succ_self _⟩

@[inline] def Offset.add (i : Offset pos) (count : Nat) : Offset pos :=
  ⟨i.val + count, Nat.lt_of_lt_of_le i.property (Nat.le_add_right ..)⟩

@[inline] def Offset.next (i : Offset pos) (s : String) : Offset pos :=
  ⟨(s.next ⟨i.val⟩).byteIdx, Nat.lt_trans i.property (String.lt_next s ⟨i.val⟩)⟩

private theorem Offset.next_gt (i : Offset pos) (s : String) : i.val < (i.next s).val :=
  String.lt_next s ⟨i.val⟩

def nameEnd (s : String) (i : Offset pos) : Offset pos :=
  if h : i.val < s.utf8ByteSize then
    let c := s.getUtf8Byte i.val h
    if letter c || digit c then nameEnd s (i.add 1) else i
  else i
termination_by s.utf8ByteSize - i.val
decreasing_by simp only [Offset.add]; omega

@[inline] def numericDigit (c : UInt8) (hex : Bool) :=
  if hex then hexDigit c else digit c

def numberEnd (s : String) (hex : Bool) (i : Offset pos) : Offset pos :=
  if h : i.val < s.utf8ByteSize then
    let c := s.getUtf8Byte i.val h
    if numericDigit c hex then numberEnd s hex (i.add 1)
    else if c == ascii '_' && numericDigit (byteAt s (i.val+1)) hex then numberEnd s hex (i.add 2)
    else i
  else i
termination_by s.utf8ByteSize - i.val
decreasing_by all_goals simp only [Offset.add]; omega

private def decimalEnd (s : String) (i : Offset pos) : Offset pos := Id.run do
  let mut stop := i
  if byteAt s i.val == ascii '.' && digit (byteAt s (i.val+1)) then
    stop := numberEnd s false (i.add 2)
  let mark := byteAt s stop.val
  if mark == ascii 'e' || mark == ascii 'E' then
    let sign := byteAt s (stop.val+1)
    let first := stop.add (if sign == ascii '-' || sign == ascii '+' then 2 else 1)
    if digit (byteAt s first.val) then return numberEnd s false (first.add 1)
  return stop

def lineEnd (s : String) (i : Offset pos) (col : Nat) : Offset pos × Nat :=
  if h : i.val < s.utf8ByteSize then
    if s.getUtf8Byte i.val h == ascii '\n' then (i,col)
    else lineEnd s (i.next s) (col+1)
  else (i,col)
termination_by s.utf8ByteSize - i.val
decreasing_by have := i.next_gt s; omega

def blockEnd (s : String) (i : Offset pos) (line col : Nat) : Option (Offset pos × Nat × Nat) :=
  if h : i.val < s.utf8ByteSize then
    let c := s.getUtf8Byte i.val h
    if c == ascii '*' && byteAt s (i.val+1) == ascii '/' then some (i.add 2,line,col+2)
    else if c == ascii '\n' then blockEnd s (i.add 1) (line+1) 1
    else blockEnd s (i.next s) line (col+1)
  else none
termination_by s.utf8ByteSize - i.val
decreasing_by
  · simp only [Offset.add]; omega
  · have := i.next_gt s; omega

def quoteEnd (s : String) (mark : UInt8) (i : Offset pos) (col : Nat) (escaped : Bool) : Option (Offset pos × Nat) :=
  if h : i.val < s.utf8ByteSize then
    let c := s.getUtf8Byte i.val h
    let after := i.next s
    if c == ascii '\n' then none
    else if c == mark && !escaped then some (after,col+1)
    else quoteEnd s mark after (col+1) (!escaped && c == ascii '\\')
  else none
termination_by s.utf8ByteSize - i.val
decreasing_by have := i.next_gt s; omega

/-- Number of additional bytes after the first, and the shared spelling. -/
@[inline] def punctuation (b second third : UInt8) : Nat × String :=
  let (one,more) := symbols[b.toNat]?.getD ("",[])
  match more.find? (·.1 == second) with
  | none => (0,one)
  | some (_,two) =>
    if two == ".." && third == ascii '=' then (2,"..=")
    else if (two == "<<" || two == ">>") && third == ascii '%' then
      (2,if two == "<<" then "<<%" else ">>%")
    else (1,two)

@[inline] def word (s : String) (physical : Bool) (pos : Nat) (b : UInt8) : Offset pos × String :=
  let next := Offset.first pos
  if letter b then
    let stop := nameEnd s next
    (stop,s.extract ⟨pos⟩ ⟨stop.val⟩)
  else if digit b then
    let hex := b == ascii '0' && byteAt s next.val == ascii 'x' && hexDigit (byteAt s (next.val+1))
    let stop := numberEnd s hex (if hex then next.add 1 else next)
    let stop := if hex then stop else decimalEnd s stop
    (stop,s.extract ⟨pos⟩ ⟨stop.val⟩)
  else if physical && b == ascii '$' then
    (next,s.extract ⟨pos⟩ ⟨next.val⟩)
  else
    let (count,symbol) := punctuation b (byteAt s next.val) (byteAt s (next.val+1))
    (next.add count,symbol)

/-- Leading trivia either advances the cursor or leaves a visible
    byte for the token reader. Only a block comment can be incomplete. -/
inductive Leading (pos : Nat) where
  | skip (i : Offset pos) (line column : Nat)
  | visible (byte : UInt8)
  | unfinished

@[inline] def lineComment (source : String) (physical : Bool) (pos : Nat) (byte : UInt8) :=
  (physical && byte == ascii '#') || (byte == ascii '/' && byteAt source (pos+1) == ascii '/')

@[inline] def leading (source : String) (physical : Bool) (pos line column : Nat)
    (h : pos < source.utf8ByteSize) : Leading pos :=
  let b := source.getUtf8Byte pos h
  let next := Offset.first pos
  if b == ascii '\n' then .skip next (line+1) 1
  else if b == ascii ' ' || b == ascii '\t' || b == ascii '\r' then
    .skip next line (column+1)
  else if lineComment source physical pos b then
    let (i,col) := lineEnd source next (column+1)
    .skip i line col
  else if b == ascii '/' && byteAt source next.val == ascii '*' then
    match blockEnd source (next.add 1) line (column+2) with
    | some (i,l,c) => .skip i l c
    | none => .unfinished
  else .visible b

/-- Consume one maximal span. The continuation receives its endpoint,
    the next source coordinate and the spelling of a visible token. -/
@[inline] def scanStep (source path : String) (physical : Bool) (pos line column : Nat)
    (h : pos < source.utf8ByteSize)
    (continueAt : Offset pos → Nat → Nat → Option String → Except String α) : Except String α :=
  let site := Site.atPosition line column
  match leading source physical pos line column h with
  | .skip i l c => continueAt i l c none
  | .unfinished => failAt path site "S_SYNTAX" "unterminated block comment"
  | .visible b =>
    let next := Offset.first pos
    if physical && (b == ascii '"' || b == ascii '`') then
      match quoteEnd source b next (column+1) false with
      | some (i,col) =>
        let spelling := source.extract ⟨pos⟩ ⟨i.val⟩
        continueAt i line col (some spelling)
      | none => failAt path site "S_SYNTAX" "unterminated quoted operand"
    else
      let (i,spelling) := word source physical pos b
      if spelling.isEmpty then failAt path site "S_SYNTAX" s!"unexpected character '{source.get ⟨pos⟩}'"
      else continueAt i line (column+(i.val-pos)) (some spelling)

@[specialize] def scanMore (source path : String) (physical : Bool) (finish : Nat → Array Token → α)
    (pos line column : Nat) (live : pos < source.utf8ByteSize) (out : Array Token) : Except String α :=
  scanStep source path physical pos line column live fun i l c spelling =>
    let site := Site.atPosition line column
    let out := match spelling with | some s => out.push (site.token s) | none => out
    if more : i.val < source.utf8ByteSize then
      scanMore source path physical finish i.val l c more out
    else .ok (finish pos (out.push ((Site.atPosition l c).token "<eof>")))
termination_by source.utf8ByteSize - pos
decreasing_by have := i.property; omega

/-- At EOF the caller can inspect the start of the last lexical span,
    including a line comment that reaches the end of a fragment. -/
@[inline] def scanWith (source path : String) (physical : Bool) (finish : Nat → Array Token → α)
    (pos line column : Nat) (out : Array Token) : Except String α :=
  if live : pos < source.utf8ByteSize then
    scanMore source path physical finish pos line column live out
  else .ok (finish pos (out.push ((Site.atPosition line column).token "<eof>")))

def scanTokens (source path : String) (physical : Bool)
    (pos line column : Nat) (out : Array Token) : Except String (Array Token) :=
  scanWith source path physical (fun _ ts => ts) pos line column out

end Lexer

def lex (path source : String) (firstLine : Nat) : Except String (Array Token) := do
  Lexer.scanTokens source path false 0 firstLine 1 #[]

def lexMixed (path source : String) (firstLine : Nat) := do
  Lexer.scanTokens source path true 0 firstLine 1 #[]

def lexFrame (path source : String) (firstLine : Nat) := lexMixed path source firstLine

end Vive.Surface
