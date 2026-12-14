-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode
import Vive.Core.IR.Word

namespace Vive.Core

@[inline] def hexPrefix (token : String) :=
  token.front == '0' && (token.get ⟨1⟩ == 'x' || token.get ⟨1⟩ == 'X')

/-- The digits after the hexadecimal prefix share the byte-escape alphabet. -/
def hexPayload? (token : String) : Option Nat :=
  if token.atEnd ⟨2⟩ then none else String.foldlAux step token token.endPos ⟨2⟩ (some 0)
where
  step (acc : Option Nat) (digit : Char) := do
    return 16 * (← acc) + (← ByteLiterals.hex digit)

/-- A nonliteral may name a word register in an instruction. Hexadecimal
    spellings, including malformed ones, never name a register. -/
def wordLiteral? (token : String) : Result (Option UInt64) := do
  unless token.front.isDigit do return none
  let n ← if hexPrefix token then do
    let some n := hexPayload? token | throw s!"malformed hexadecimal word literal '{token}'"
    pure (some n)
  else pure token.toNat?
  let some n := n | return none
  unless n < 2^64 do throw s!"word literal '{token}' is out of range"
  return some n.toUInt64

/-- Decode a full-width packed integer for a table or column. -/
def WordTable.byteEntry (width : IR.WordWidth) (token : String) : Result UInt64 := do
  let bytes ← ByteLiterals.decodePacked token
  let count := width.bits / 8
  unless bytes.size == count do
    throw s!"big-endian entry has {bytes.size} bytes, expected {count} for u{width.bits}"
  return bytes.foldl (fun word byte => (word <<< 8) ||| byte.toUInt64) 0

end Vive.Core
