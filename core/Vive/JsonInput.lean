-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Escape
import Vive.Core.ByteLiterals.Hex
import Lean.Data.Json.Parser

namespace Vive.JsonInput
open Lean Std.Internal.Parsec

/-- ASCII punctuation cannot occur in the middle of a UTF-8 scalar.
    Keep a byte cursor for tokens and decode scalars in escaped strings. -/
@[inline] private def byte (s : String) (i : Nat) : Char :=
  if h : i < s.utf8ByteSize then inline Char.ofUInt8 (s.getUtf8Byte i h) else '\x00'

open Vive.Core.ByteLiterals in
private def codeUnit? (s : String) (i : Nat) : Option Nat := do
  let a ← hex (byte s i)
  let b ← hex (byte s (i+1))
  let c ← hex (byte s (i+2))
  let d ← hex (byte s (i+3))
  return ((a * 16 + b) * 16 + c) * 16 + d

private def surrogatePair? (s : String) (next high : Nat) : Option (Nat × Char) := do
  guard (0xd800 ≤ high && high < 0xdc00)
  guard (byte s next == '\\' && byte s (next+1) == 'u')
  let low ← codeUnit? s (next+2)
  guard (0xdc00 ≤ low && low < 0xe000)
  return (next+6, Char.ofNat (0x10000 + 0x400 * (high - 0xd800) + (low - 0xdc00)))


/-- An unpaired backslash starts an escape. ASCII markers cannot occur
    inside a UTF-8 scalar. -/
private def nextUnicode (s : String) (i : Nat) : String.Pos :=
  Text.walkBytes s s.utf8ByteSize (Nat.le_refl _)
    (fun _ slash b => slash && b == 'u'.toNat.toUInt8)
    (fun slash b => !slash && b == '\\'.toNat.toUInt8)
    (fun i _ => ⟨i-1⟩) (fun _ _ => s.endPos) i false

/-- Lean 4.19 decodes each Unicode escape independently. Join valid surrogate
    pairs before parsing. Skipping escaped backslashes preserves literal text. -/
private def joinSurrogates? (input : String) : Option String := Id.run do
  let mut cursor := 0
  let mut copied : String.Pos := 0
  let mut output := ""
  while true do
    let slash := nextUnicode input cursor
    unless slash < input.endPos do break
    cursor := slash.byteIdx + 2
    if let some high := codeUnit? input cursor then
      if let some (stop, scalar) := surrogatePair? input (cursor+4) high then
        output := (output ++ input.extract copied slash).push scalar
        copied := ⟨stop⟩
        cursor := stop
  return if copied == 0 then none else some (output ++ input.extract copied input.endPos)

/-- Only a `\uD` or `\ud` prefix can start a surrogate. Keep the previous
    byte, ignoring unescaped `u`, to avoid copying ordinary JSON bodies. -/
def joinSurrogateBytes (bytes : ByteArray) : ByteArray :=
  let beforeSurrogate (prev b : UInt8) :=
    if b == 'u'.toNat.toUInt8 && prev != '\\'.toNat.toUInt8 then some 0
    else if prev == 'u'.toNat.toUInt8 && (b == 'd'.toNat.toUInt8 || b == 'D'.toNat.toUInt8) then none
    else some b
  if (bytes.foldlM beforeSurrogate 0).isSome then bytes
  else ((String.fromUTF8? bytes).bind joinSurrogates?).elim bytes String.toUTF8

open Std.Internal (Parsec)
open Std.Internal.Parsec.String

@[inline] private def scan (s : String) (i : Nat) (stop : Char → Bool) :=
  let finish := fun i (_ : Unit) => i
  Text.walkBytes s s.utf8ByteSize (Nat.le_refl _)
    (fun _ _ b => stop (inline Char.ofUInt8 b)) (fun _ _ => ()) finish finish i ()

/-- Share the scan after the first whitespace byte across token readers. -/
private def afterSpace (s : String) (i : Nat) :=
  scan s (i+1) (!·.isWhitespace)

@[inline] private def spaces (s : String) (i : Nat) :=
  if (byte s i).isWhitespace then afterSpace s i else i

@[inline] private def fromIterator (p : Parser α) (s : String) : Parsec Nat α := fun i =>
  match p ⟨s,⟨i⟩⟩ with
  | .success next v => .success next.i.byteIdx v
  | .error next e => .error next.i.byteIdx e

private def escaped (s : String) : Parsec Nat Char := fun pos =>
  let high := if byte s pos == 'u' then codeUnit? s (pos+1) else none
  match high with
  | none => fromIterator Json.Parser.escapedChar s pos
  | some n =>
    if let some (last,c) := surrogatePair? s (pos+5) n then .success last c
    else .success (pos+5) (Char.ofNat n)

@[inline] private def shortEscape (c : Char) : Option Char :=
  match c with
  | '\\' | '/' | '"' => some c
  | 't' => some '\t' | 'f' => some '\x0c' | 'r' => some '\r'
  | 'n' => some '\n' | 'b' => some '\x08' | _ => none

/-- Read the rest of an escaped string one scalar at a time. -/
private partial def stringTail (s : String) (out : String) : Parsec Nat String := fun pos =>
  let c := byte s pos
  if c == '"' then .success (spaces s (pos+1)) out
  else if c == '\\' then
    match shortEscape (byte s (pos+1)) with
    | some ch => stringTail s (out.push ch) (pos+2)
    | none => (escaped s >>= fun ch => stringTail s (out.push ch)) (pos+1)
  else if c.val < 128 then
    if c < ' ' then fromIterator (Json.Parser.strCore out) s pos
    else stringTail s (out.push c) (pos+1)
  else
    let ch := Text.scalarAt s pos
    stringTail s (out.push ch) (pos + inline ch.utf8Size)

private def plainEnd (s : String) (i : Nat) := scan s (i+1) Text.needsJsonEscape

/-- An unescaped prefix is already a contiguous UTF-8 string. -/
@[inline] private def quoted (s : String) : Parsec Nat String := fun i =>
  let end_ := plainEnd s i
  let text := s.extract ⟨i+1⟩ ⟨end_⟩
  if byte s end_ == '"' then .success (spaces s (end_+1)) text
  else stringTail s text end_

@[inline] private def expect (s : String) (c : Char) : Parsec Nat Unit := fun i =>
  if byte s i == c then .success i ()
  else fromIterator (Json.Parser.lookahead (· == c) (toString c)) s i

@[inline] private def keyword (s word : String) (v : Json) : Parsec Nat Json := fun i =>
  if s.substrEq ⟨i⟩ word 0 word.utf8ByteSize then .success (spaces s (i+word.utf8ByteSize)) v
  else fromIterator Json.Parser.anyCore s i

/-- Read successive ASCII digits into an exact mantissa or exponent. -/
private def digits (s : String) (start n : Nat) : Nat × Nat :=
  let finish := fun i (v : Nat) => (i,v)
  Text.walkBytes s s.utf8ByteSize (Nat.le_refl _)
    (fun _ _ b => b < 48 || b > 57) (fun acc b => 10 * acc + (b-48).toNat)
    finish finish start n

/-- Accumulate an exact decimal mantissa. A leading zero ends the
    integral part. Lean's JSON number shifts preserve its exact precision. -/
private def number (s : String) : Parsec Nat Json := fun i =>
  let negative := byte s i == '-'
  let start := if negative then i+1 else i
  let (stop,n) := if byte s start == '0' then (start+1,0) else digits s start 0
  let decimal := byte s stop == '.'
  let (pos,n) := if decimal then digits s (stop+1) n else (stop,n)
  let places := if decimal then pos - (stop+1) else 0
  if stop == start || (decimal && (places == 0 || places > USize.size)) then fromIterator Json.Parser.anyCore s i
  else
    let v : JsonNumber := ⟨if negative then -(n : Int) else n, places⟩
    let b := byte s pos
    if b == 'e' || b == 'E' then
      let sign := byte s (pos+1)
      let negativeExponent := sign == '-'
      let first := if negativeExponent || sign == '+' then pos+2 else pos+1
      let (last,power) := digits s first 0
      if first == last || (!negativeExponent && power > USize.size) then
        fromIterator (Json.num <$> Json.Parser.exponent v) s pos
      else .success (spaces s last) (.num (if negativeExponent then v.shiftr power else v.shiftl power))
    else .success (spaces s pos) (.num v)

private abbrev Fields := RBNode String (fun _ => Json)

/-- A nonempty child saves its enclosing container and completed siblings.
    Scalars and empty containers go directly to their consumer. -/
private inductive Parent where
  | root
  | array (items : Array Json) (rest : Parent)
  | field (items : Fields) (key : String) (rest : Parent)

@[inline] private def item (s : String) (nest : Char → Parsec Nat Json)
    (atom : Json → Parsec Nat Json) : Parsec Nat Json := fun i =>
  let c := byte s i
  match c with
  | '[' | '{' =>
    let array := c == '['
    let start := spaces s (i+1)
    if byte s start == (if array then ']' else '}') then
      atom (if array then .arr #[] else .obj .leaf) (spaces s (start+1))
    else nest c start
  | '"' => (quoted s >>= fun t => atom (.str t)) i
  | 't' => (keyword s "true" (.bool true) >>= atom) i
  | 'f' => (keyword s "false" (.bool false) >>= atom) i
  | 'n' => (keyword s "null" .null >>= atom) i
  | _ => (number s >>= atom) i

@[inline] private def follow (s : String) (close : Char) (kind : String) (wrap : α → Json)
    (done : Json → Parsec Nat Json) (more : α → Parsec Nat Json) (items : α) : Parsec Nat Json := fun i =>
  let c := byte s i
  if c == close then done (wrap items) (spaces s (i+1))
  else if c == ',' then more items (spaces s (i+1))
  else fromIterator (any *> fail ("unexpected character in " ++ kind)) s i

@[inline] private def nextElement (s : String) := follow s ']' "array" Json.arr
@[inline] private def nextField (s : String) := follow s '}' "object" Json.obj

mutual
  private partial def nest (s : String) (parent : Parent) (c : Char) : Parsec Nat Json := fun i =>
    if c == '[' then element s parent #[] i else field s parent .leaf i

  private partial def element (s : String) (parent : Parent) (xs : Array Json) : Parsec Nat Json :=
    item s (fun c => nest s (.array xs parent) c)
      (fun v => nextElement s (finish s parent) (element s parent) (xs.push v))

  private partial def field (s : String) (parent : Parent) (xs : Fields) : Parsec Nat Json := do
    expect s '"'
    let key ← quoted s
    expect s ':'
    fun i => item s (fun c => nest s (.field xs key parent) c)
      (fun v => nextField s (finish s parent) (field s parent) (xs.insert compare key v)) (spaces s (i+1))

  private partial def finish (s : String) (parent : Parent) (v : Json) : Parsec Nat Json := fun i =>
    match parent with
    | .root => .success i v
    | .array xs up => nextElement s (finish s up) (element s up) (xs.push v) i
    | .field xs key up => nextField s (finish s up) (field s up) (xs.insert compare key v) i
end

private def value (s : String) : Parsec Nat Json := item s (nest s .root) pure

private def document : Parser Json := fun it =>
  match value it.s it.i.byteIdx with
  | .success i x => .success ⟨it.s,⟨i⟩⟩ x
  | .error i e => .error ⟨it.s,⟨i⟩⟩ e

/-- A malformed document with escaped pairs has diagnostic positions in
    the joined string. Only that case needs a second parse. -/
def parse (input : String) : Except String Json :=
  let run := Parser.run (ws *> document <* eof)
  let result := run input
  if result.isOk then result else (joinSurrogates? input).elim result run

def readFile (path : System.FilePath) : IO Json := do
  IO.ofExcept (parse (← IO.FS.readFile path))

end Vive.JsonInput
