-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeConstructors
import Vive.Core.WordLiteral
import Vive.IEEE.Bits
import Vive.Surface.Syntax.Scope

/-! Read scalar literals, domain endpoints and bit selections. -/
namespace Vive.Surface.Frame

/-- A positional prefix can omit any suffix covered by declared defaults. -/
def defaultSuffix (missing : Nat) (defaults : List α) : List α :=
  let n := defaults.length
  if missing ≤ n then defaults.drop (n - missing) else []

def defaultLiteral (site : Site) (n : Int) :=
  let e := Expr.literal (site.token (toString n.natAbs)) n.natAbs
  if n < 0 then Expr.unary (site.token "-") e else e

def encodingWidth? : Core.Ty → Option Nat
  | .fp p => some p.width
  | ty => ty.intDomain?.map (·.rep.bits)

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
  match member with
  | .width => return .integer (← encodingWidth? scalar)
  | .bitMask => return .integer (2 ^ (← encodingWidth? scalar) - 1)
  | .msbMask => return .integer (2 ^ ((← encodingWidth? scalar) - 1))
  | _ => pure ()
  if let .fp p := scalar then
    match member with
    | .fractionBits => return .integer p.fractionBits
    | .exponentBits => return .integer p.exponentBits
    | .bias => return .integer p.bias
    | .infinity | .nan =>
      let bits := (if member matches .nan then IEEE.quietNaN p else IEEE.infinity p false).toNat
      return if raw then .integer bits else .floating p bits
    | _ => none
  let d ← scalar.intDomain?
  if member matches .signed then return .integer (if d.rep.signed then 1 else 0)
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
def integerConstant? (raw : String) : Except String (Option Int) := do
  if let some n ← Core.wordLiteral? raw then return some (.ofNat n.toNat)
  return integerMember? raw

/-- Offsets are relative to the stored representation, before sign extension
    to a word. A selection ending at bit 64 needs no mask. -/
def encodingWindow? (part : EncodingPart) (ty : Core.Ty) : Option (Nat × Nat) := do
  if part matches .bits then return (0,64)
  let width ← encodingWidth? ty
  let half := width / 2
  return match part with
    | .msb => (width - 1, 1)
    | .high => (half, half)
    | .low => (0, half)
    | .bits => (0,64)

end Vive.Surface.Frame
