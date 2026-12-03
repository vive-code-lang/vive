-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Hexadecimal
import Vive.Core.Decimal
import Vive.IEEE.Ambient.Instruction

/-!
# Exact hexadecimal literals in a native formula

The significand and signed binary exponent come directly from the
hexadecimal token. Building their field encoding and reading it back
ensures that the C constant represents the exact quantity at its
declared precision. The negative form is the ordinary C unary minus.
-/

namespace Vive.C.Floating.Ambient

open IEEE IEEE.Ambient
namespace Literal

def parts? : List Char → Option (List Char × List Char)
  | '0'::'x'::raw =>
    match (String.mk raw).splitOn "p" with
    | [ds, exponent] => some (ds.toList,exponent.toList)
    | _ => none
  | _ => none

def unsuffix? (p : Precision) (src : List Char) : Option (List Char) :=
  match p with
  | .binary32 => match src.reverse with | 'f'::body => some body.reverse | _ => none
  | .binary64 => some src

def coefficient? (p : Precision) (token : String) : Option (Nat × Int) := do
  let (ds,exponent) ← parts? token.toList
  guard (ds ≠ [])
  let n ← Hexadecimal.digits? ds 0
  let exp ← unsuffix? p exponent
  return (n, ← Core.decimalInt? (String.mk exp))

def candidate (p : Precision) (n : Nat) (t : Int) : Raw p :=
  let exp := (t+p.bias+p.fractionBits).toNat
  BitVec.ofNat p.width (if n < p.unit then n else exp * p.unit + (n - p.unit))

def verified? (p : Precision) (n : Nat) (t : Int) : Option (Raw p) := do
  let x := candidate p n t
  let .finite false m u := decode p x | none
  guard (m = n ∧ u = t)
  return x

def read? (p : Precision) (token : String) : Option UInt64 := do
  let (n,t) ← coefficient? p token
  return wordBits (← verified? p n t)

end Literal

end Vive.C.Floating.Ambient
