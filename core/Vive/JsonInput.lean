-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Scan
import Lean.Data.Json.Parser

namespace Vive.JsonInput
open Lean Std.Internal.Parsec

private def codeUnit : Std.Internal.Parsec.String.Parser Nat := do
  let hex := Json.Parser.hexChar
  let a ← hex
  let b ← hex
  let c ← hex
  let d ← hex
  return ((a * 16 + b) * 16 + c) * 16 + d

private def surrogatePair? (start : String.Iterator) : Option (String.Iterator × Char) := do
  let .success next high := codeUnit start | none
  guard (0xd800 ≤ high && high < 0xdc00)
  let .success stop low := (Std.Internal.Parsec.String.skipString "\\u" *> codeUnit) next | none
  guard (0xdc00 ≤ low && low < 0xe000)
  return (stop, Char.ofNat (0x10000 + 0x400 * (high - 0xd800) + (low - 0xdc00)))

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
    if let some (stop, scalar) := surrogatePair? ⟨input,⟨cursor⟩⟩ then
      output := (output ++ input.extract copied slash).push scalar
      copied := stop.i
      cursor := stop.i.byteIdx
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
