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

structure Token extends Site where
  text : String
  /-- Resolver preserves a bare constructor spelling when qualifying a call. -/
  constructorName : Option String := none
  deriving Inhabited, Repr

def Site.token (s : Site) (text : String) : Token := {s with text}

def Token.tagName (t : Token) := t.constructorName.getD t.text

def failAt (path : String) (site : Site) (code message : String) : Except String α :=
  .error s!"{path}:{site.line}:{site.column}: {code}: {message}"

namespace Lexer

/-- At end of input, zero cannot extend an ASCII token. Decode UTF-8 only for
    comment columns and diagnostics, where source characters matter. -/
@[inline] private def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUtf8Byte i h else 0

@[inline] def ascii (c : Char) := c.toNat.toUInt8
@[inline] private def letter (b : UInt8) := (ascii 'A' ≤ b && b ≤ ascii 'Z') || (ascii 'a' ≤ b && b ≤ ascii 'z') || b == ascii '_'
@[inline] def digit (b : UInt8) := ascii '0' ≤ b && b ≤ ascii '9'
@[inline] def hexDigit (b : UInt8) := digit b || (ascii 'A' ≤ b && b ≤ ascii 'F') || (ascii 'a' ≤ b && b ≤ ascii 'f')

/-- Single-character punctuation and its legal continuations, indexed by the
    first ASCII byte. Every occurrence shares its punctuation spelling. -/
private def symbols : Array (String × List (UInt8 × String)) := Id.run do
  let mut table := Array.replicate 128 ("",[])
  for c in "{}();,:.+*<>=!?/%&|^[]-@".toList do
    table := table.set! c.toNat (String.singleton c,[])
  for s in ["+%","-%","*%","==",":=","!=","<=",">=","<<",">>","||","&&","..","->","=>"] do
    table := table.modify s.front.toNat fun (one,more) => (one,(byteAt s 1,s)::more)
  return table

private partial def nameEnd (s : String) (i : Nat) : Nat :=
  let c := byteAt s i
  if letter c || digit c then nameEnd s (i+1) else i

@[inline] private def numericDigit (c : UInt8) (hex : Bool) :=
  if hex then hexDigit c else digit c

private partial def numberEnd (s : String) (hex : Bool) (i : Nat) : Nat :=
  if h : i < s.utf8ByteSize then
    let c := s.getUtf8Byte i h
    if numericDigit c hex then numberEnd s hex (i+1)
    else if c == ascii '_' && numericDigit (byteAt s (i+1)) hex then numberEnd s hex (i+2)
    else i
  else i

private partial def scanTokens (source path : String) (physical : Bool)
    (pos line column : Nat) (out : Array Token) : Except String (Array Token) :=
  let site := Site.atPosition line column
  if h : pos < source.utf8ByteSize then
    let b := source.getUtf8Byte pos h
    let next := pos+1
    if b == ascii '\n' then scanTokens source path physical next (line+1) 1 out
    else if b == ascii ' ' || b == ascii '\t' || b == ascii '\r' then scanTokens source path physical next line (column+1) out
    else if (physical && b == ascii '#') || (b == ascii '/' && byteAt source next == ascii '/') then
      let rec skip (i col : Nat) : Nat × Nat :=
        if i < source.utf8ByteSize && byteAt source i != ascii '\n' then skip (source.next ⟨i⟩).byteIdx (col+1)
        else (i,col)
      let (i,col) := skip next (column+1)
      scanTokens source path physical i line col out
    else if b == ascii '/' && byteAt source next == ascii '*' then
      let rec skipBlock (i l col : Nat) : Except String (Array Token) :=
        if h : i < source.utf8ByteSize then
          let c := source.getUtf8Byte i h
          if c == ascii '*' && byteAt source (i+1) == ascii '/' then
            scanTokens source path physical (i+2) l (col+2) out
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
          scanTokens source path physical after line (col+1) (out.push (site.token word))
        else quoted after (col+1) (!escaped && c == ascii '\\')
      quoted next (column+1) false
    else
      let (stop,spelling) := if letter b then
        let stop := nameEnd source next
        (stop,source.extract ⟨pos⟩ ⟨stop⟩)
      else if digit b then
        let hex := b == ascii '0' && byteAt source next == ascii 'x' && hexDigit (byteAt source (next+1))
        let stop := numberEnd source hex (if hex then next+1 else next)
        (stop,source.extract ⟨pos⟩ ⟨stop⟩)
      else
        if physical && (b == ascii '$' || b == ascii '~') then
          (next,source.extract ⟨pos⟩ ⟨next⟩)
        else
          let (one,more) := symbols[b.toNat]?.getD ("",[])
          match more.find? (·.1 == byteAt source next) with
          | some (_,two) =>
            if (two == "<<" || two == ">>") && byteAt source (next+1) == ascii '%' then
              (next+2,if two == "<<" then "<<%" else ">>%")
            else (next+1,two)
          | none => (next,one)
      if spelling.isEmpty then failAt path site "S_SYNTAX" s!"unexpected character '{source.get ⟨pos⟩}'"
      else scanTokens source path physical stop line (column+(stop-pos)) (out.push (site.token spelling))
  else .ok (out.push (site.token "<eof>"))

end Lexer

def lex (path source : String) (firstLine : Nat) : Except String (Array Token) := do
  Lexer.scanTokens source path false 0 firstLine 1 #[]

def lexMixed (path source : String) (firstLine : Nat) := do
  Lexer.scanTokens source path true 0 firstLine 1 #[]

def lexFrame (path source : String) (firstLine : Nat) := lexMixed path source firstLine

end Vive.Surface
