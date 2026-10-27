import Vive.Values.KeyLower
import Vive.Values.Reference.Machine

/-! Execute checked table initializers for native emission. -/
namespace Vive.Values

open Reference Reference.Machine

/-- Materialize a checked unary initializer by executing its ordinary body for
    each index. Private initializers use their in-place word, not the host ABI. -/
def tabulateWords (p : Checked) (name : String) (count bits : Nat) : Result (Array UInt64) := do
  let root ← findProc p name
  let spec := root.decl.tabulate
  let source := ((spec.map (·.sourceName)).filter (!·.isEmpty)).getD name
  let loc := ((spec.map (·.location)).filter (!·.isEmpty)).getD root.decl.location
  let context := s!"{loc}: tabulate '{source}'"
  let validate := if spec.isSome then TableSpec.checkCount count else checkTableInitializer p root count
  validate.mapError fun message => s!"{context}: {message}"
  let p ← lowerKeys p name (keepConcrete := true)
  let proc ← findProc p name
  let start := frame proc #[none]
  let limit := 2 ^ min bits 64
  let mut values := Array.emptyWithCapacity count
  for i in [:count] do
    let result : Result UInt64 := do
      let f := { start with slots := start.slots.set! 0 (some (.word i.toUInt64)) }
      let (stop, _) ← exec p {} 100000 f [] {}
      match stop with
      | .fault message => throw message
      | .returned false _ => throw "initializer refused"
      | .returned true slots => readArg slots (.reg 0)
    let value ← result.mapError fun message => s!"{context}[{i}]: {message}"
    if value.toNat ≥ limit then
      throw s!"{context}[{i}]: value {value} does not fit in u{bits}"
    values := values.push value
  return values

end Vive.Values
