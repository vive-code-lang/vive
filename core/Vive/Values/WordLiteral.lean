import Vive.Values.IR.Declarations

namespace Vive.Values

/-- A nonliteral may name a word register in an instruction. Hexadecimal
    spellings, including malformed ones, never name a register. -/
def wordLiteral? (token : String) : Result (Option UInt64) := do
  unless token.front.isDigit do return none
  let n ← if token.startsWith "0x" || token.startsWith "0X" then do
    let decoded := if token.length > 2 && !token.contains '_' then Lean.Syntax.decodeNatLitVal? token else none
    let some n := decoded | throw s!"malformed hexadecimal word literal '{token}'"
    pure (some n)
  else pure token.toNat?
  let some n := n | return none
  unless n < 2^64 do throw s!"word literal '{token}' is out of range"
  return some n.toUInt64

end Vive.Values
