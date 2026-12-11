-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode

namespace Vive.Core

/-- The digits after the hexadecimal prefix share the byte-escape alphabet. -/
def hexNatural? (digits : String) : Option Nat :=
  if digits.isEmpty then none else digits.foldl step (some 0)
where
  step (acc : Option Nat) (digit : Char) := do
    return 16 * (← acc) + (← ByteLiterals.hex digit)

/-- A nonliteral may name a word register in an instruction. Hexadecimal
    spellings, including malformed ones, never name a register. -/
def wordLiteral? (token : String) : Result (Option UInt64) := do
  unless token.front.isDigit do return none
  let n ← if token.startsWith "0x" || token.startsWith "0X" then do
    let some n := hexNatural? (token.drop 2) | throw s!"malformed hexadecimal word literal '{token}'"
    pure (some n)
  else pure token.toNat?
  let some n := n | return none
  unless n < 2^64 do throw s!"word literal '{token}' is out of range"
  return some n.toUInt64

end Vive.Core
