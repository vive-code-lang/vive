-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.Parser

namespace Vive.JsonInput
open Lean Std.Internal.Parsec

private def codeUnit : Std.Internal.Parsec.String.Parser Nat := do
  Std.Internal.Parsec.String.skipString "\\u"
  let hex := Json.Parser.hexChar
  let a ← hex
  let b ← hex
  let c ← hex
  let d ← hex
  return ((a * 16 + b) * 16 + c) * 16 + d

private def surrogatePair? (start : String.Iterator) : Option (String.Iterator × Char) := do
  let .success next high := codeUnit start | none
  guard (0xd800 ≤ high && high < 0xdc00)
  let .success stop low := codeUnit next | none
  guard (0xdc00 ≤ low && low < 0xe000)
  return (stop, Char.ofNat (0x10000 + 0x400 * (high - 0xd800) + (low - 0xdc00)))

/-- ASCII delimiters cannot start inside a UTF-8 scalar. Skip short escapes
    in pairs, including an escaped backslash before a literal `u`. -/
private def nextUnicode (s : String) (i : Nat) : String.Pos :=
  if h : i + 1 < s.utf8ByteSize then
    if s.getUtf8Byte i (by omega) != '\\'.toNat.toUInt8 then nextUnicode s (i+1)
    else if s.getUtf8Byte (i+1) h == 'u'.toNat.toUInt8 then ⟨i⟩
    else nextUnicode s (i+2)
  else s.endPos
termination_by s.utf8ByteSize - i

/-- Lean 4.19 decodes each Unicode escape independently. Join valid surrogate
    pairs before parsing. Skipping escaped backslashes preserves literal text. -/
private def joinSurrogates? (input : String) : Option String := Id.run do
  let mut cursor := input.mkIterator
  let mut copied : String.Pos := 0
  let mut output := ""
  while true do
    let slash : String.Iterator := ⟨input,nextUnicode input cursor.i.byteIdx⟩
    unless slash.hasNext do break
    if let some (stop, scalar) := surrogatePair? slash then
      output := (output ++ input.extract copied slash.i).push scalar
      copied := stop.i
      cursor := stop
    else
      cursor := slash.next.next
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

def parse (input : String) : Except String Json :=
  Json.parse ((joinSurrogates? input).getD input)

def readFile (path : System.FilePath) : IO Json := do
  IO.ofExcept (parse (← IO.FS.readFile path))

end Vive.JsonInput
