-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeConstructors
import Vive.Core.TypeLayout
import Vive.IEEE.Bits
import Vive.Surface.Syntax.Scope

/-! Read scalar literals, domain endpoints and bit selections. -/
namespace Vive.Surface.Frame

export Core.TypeLayout (encodingWidth?)

def specialBits (p : IEEE.Precision) (nan : Bool) : Nat :=
  (if nan then IEEE.quietNaN p else IEEE.infinity p false).toNat

/-- A raw endpoint selects its type before asking the current scope to resolve it. -/
def scalarMember? (resolve : String → Option Core.Ty)
    (ty : String) (member : NumericMember) : Option ScalarEndpoint := do
  let raw := member matches .bits
  let (ty,member) ← if !raw then some (ty,member) else do
    let key := (ty.splitOn ".").getLast!
    let selected ← NumericMember.named? key
    guard (selected matches .infinity | .nan | .lower | .upper)
    pure (ty.dropRight (key.length + 1), selected)
  let scalar ← resolve ty
  if raw then guard (encodingWidth? scalar).isSome
  if let .query kind := member then
    if let .var name := scalar then return .query name kind
    return .integer (← Core.TypeLayout.numeric? scalar kind)
  if member matches .infinity | .nan then
    let nan := member matches .nan
    let key := if nan then "nan" else "inf"
    match scalar with
    | .fp p => return if raw then .integer (specialBits p nan) else .typed p.spelling key
    | .var n => return .typed n key
    | _ => none
  if let .var n := scalar then
    guard (!raw)
    match member with
    | .lower => return .typed n "min"
    | .upper => return .typed n "max"
    | _ => none
  let d ← scalar.intDomain?
  let n ← member.bound? d.lo d.hi
  return .integer (if raw then n % (UInt64.size : Int) else n)

/-- Declarations can select an integer-valued property of a built-in type
    before there is a local scope or a typed expression. -/
def integerMember? (raw : String) : Option Int := do
  let [ty,key] := raw.splitOn "." | none
  let member ← NumericMember.named? key.trim
  let .integer n ← scalarMember? Core.TypeExpr.builtinAtom ty.trim member | none
  return n

/-- Read a literal or built-in property in a code or attribute declaration. -/
def integerConstant? (raw : String) : Option Int :=
  (number.value? raw).map Int.ofNat <|> integerMember? raw

/-- A computed row cell is a constant count like a literal. A generic
    type supplies its layout query when the operation is specialized. -/
def bitCount (count : Expr) : Except String Expr := do
  let count := match count with
    | .call {role := .integer _, ..} ⟨[.literal t n]⟩ => Expr.literal t n
    | _ => count
  if let .literal _ n := count then
    if n > 64 then throw "bit count exceeds word width"
    return count
  if let .field _ {role := .typeQuery _, text := op, ..} := count then
    match Source.LayoutQuery.fromOp? op with
    | some .width | some .fractionBits | some .exponentBits => return count
    | _ => pure ()
  throw "expected a constant bit count"

/-- Offsets are relative to the stored representation, before sign extension
    to a word. A selection ending at bit 64 needs no mask. -/
def encodingWindow? (part : EncodingPart) (ty : Core.Ty) : Option (Nat × Nat) := do
  if part matches .bits && ty matches .var _ then return (0,64)
  let width ← encodingWidth? ty
  let half := width / 2
  return match part with
    | .msb => (width - 1, 1)
    | .high => (half, half)
    | .low => (0, half)
    | .bits => (0,64)

end Vive.Surface.Frame
