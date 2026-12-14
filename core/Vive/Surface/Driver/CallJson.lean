-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json
import Vive.Core.IR.Integer
import Vive.JsonInput

namespace Vive.Surface.Driver
open Lean

def field? (obj : Json) (name : String) := (obj.getObjVal? name).toOption

private def safeInteger : Int := Core.IntegerBounds.upper false 53

/-- Surface uses decimal strings for values outside the JSON safe integer range. -/
def integerJson (number : Int) : Json :=
  if -safeInteger ≤ number && number ≤ safeInteger then toJson number else .str (toString number)

/-- Accept the same unquoted inputs as package calls, or one JSON array. -/
def inputArray (args : List String) : Except String (Array Json) := do
  let values : List Json ← args.mapIdxM fun i arg => do
    if let some n := Core.decimalInt? arg then return integerJson n
    if arg.startsWith "hex:" || arg.startsWith "span:" || arg.startsWith "bits:" then return .str arg
    let value ← (JsonInput.parse arg).mapError fun reason =>
      s!"--inputs argument {i+1} must be a number, true, false, hex:bytes, span:words, bits:word or JSON ({reason})"
    -- JsonNumber's integer mantissa loses the sign of a decimal zero.
    if let .num n := value then
      if n.mantissa == 0 && arg.startsWith "-" then return .str arg
    return value
  match values with
  | [.arr xs] => return xs
  | _ => return values.toArray

/-- A missing argument list denotes a call with no inputs. -/
def requestInputs (r : Json) : Except String (Array Json) :=
  match field? r "inputs" with
  | none => .ok #[]
  | some (.arr values) => .ok values
  | some _ => .error "inputs must be a JSON array"

/-- Decode a canonical integer before choosing the carrier from the declared type. -/
def inputInteger? (v : Json) : Option Int := do
  if let .str text := v then
    let x ← text.toInt?
    guard (toString x == text && (x < -safeInteger || safeInteger < x) &&
      Core.IntegerBounds.lower true 64 ≤ x && x < Core.IntegerBounds.pow2 64)
    return x
  let .num n := v | none
  guard (n.exponent == 0)
  let x := n.mantissa
  guard (-safeInteger ≤ x && x ≤ safeInteger)
  return x

end Vive.Surface.Driver
