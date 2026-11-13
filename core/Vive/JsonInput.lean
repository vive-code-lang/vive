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

/-- Lean 4.19 decodes each Unicode escape independently. Join valid surrogate
    pairs before parsing. Skipping escaped backslashes preserves literal text. -/
def parse (input : String) : Except String Json := Id.run do
  let mut cursor := input.mkIterator
  let mut copied : String.Pos := 0
  let mut output := ""
  while true do
    let slash := cursor.find (· == '\\')
    unless slash.hasNext do break
    if let some (stop, scalar) := surrogatePair? slash then
      output := (output ++ input.extract copied slash.i).push scalar
      copied := stop.i
      cursor := stop
    else
      cursor := slash.next.next
  return Json.parse (if copied == 0 then input else output ++ input.extract copied input.endPos)

def readFile (path : System.FilePath) : IO Json := do
  IO.ofExcept (parse (← IO.FS.readFile path))

end Vive.JsonInput
