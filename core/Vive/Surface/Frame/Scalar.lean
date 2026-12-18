-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import Vive.Core.TypeConstructors
import Vive.Core.TypeLayout
import Vive.IEEE.Bits
import Vive.Surface.Syntax.Scope

/-! Read scalar literals, domain endpoints and bit selections. -/
namespace Vive.Surface.Frame

export Core.TypeLayout (encodingWidth?)

def specialBits (p : IEEE.Precision) (nan : Bool) : Nat :=
  (if nan then IEEE.quietNaN p else IEEE.infinity p false).toNat

/-- The storage gives the value. The scoped type keeps arguments erased by that storage. -/
def scalarMember? (resolve : String → Option Core.Ty)
    (ty : String) (member : NumericMember) (scope : String → Option String := some) :
    Option ScalarEndpoint := do
  let raw := member matches .bits
  let (ty,member) ← if !raw then some (ty,member) else do
    let key := Identifier.short ty
    let selected ← NumericMember.named? key
    guard (selected matches .infinity | .nan | .lower | .upper)
    pure (ty.dropRight (key.length + 1), selected)
  let ty ← scope ty
  let scalar ← resolve ty
  if raw then guard (encodingWidth? scalar).isSome
  if let .query kind := member then
    if let .var name := scalar then return .query name kind
    return .integer "word" (← Core.TypeLayout.numeric? scalar kind)
  if member matches .infinity | .nan then
    let nan := member matches .nan
    let key := if nan then "nan" else "inf"
    match scalar with
    | .fp p => return if raw then .encoding (specialBits p nan) else .typed ty key
    | .var _ => return .typed ty key
    | _ => none
  if let .var _ := scalar then
    guard (!raw)
    match member with
    | .lower => return .typed ty "min"
    | .upper => return .typed ty "max"
    | _ => none
  let d ← scalar.intDomain?
  let n ← member.bound? d.lo d.hi
  return if raw then .encoding (Core.intWord n).toNat else .integer ty n

/-- A built-in property needs no local scope. Keep its type for bound inputs. -/
def builtinMember? (raw : String) : Option ScalarEndpoint := do
  let [ty,key] := raw.splitOn "." | none
  let member ← NumericMember.named? key.trim
  scalarMember? Core.TypeExpr.builtinAtom ty.trim member

def integerMember? (raw : String) : Option Int := do
  (← builtinMember? raw).value?

/-- Read a literal or built-in property in a code or attribute declaration. -/
def integerConstant? (raw : String) : Option Int :=
  (number.value? raw).map Int.ofNat <|> integerMember? raw

/-- A computed row cell is a constant count like a literal. A generic
    type supplies its layout query when the operation is specialized. -/
def bitCount (count : Expr) : Except String Expr := do
  let count := count.constantDigits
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
