-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode

/-!
# Hexadecimal digits in C numeric literals

Accumulate in unbounded integers, checking each digit before
multiplying the previous prefix by sixteen.
-/

namespace Vive.C.Hexadecimal

/-- Split the mantissa and exponent, or the digits around a radix point. -/
def split? (sep : Char) (src : List Char) : Option (List Char × List Char) :=
  match src.span (· != sep) with
  | (_, []) => none
  | (left, _::right) => if sep ∈ right then none else some (left, right)

def digits? : List Char → Nat → Option Nat
  | [], n => some n
  | c::cs, n => (Core.ByteLiterals.hex c).bind fun k => digits? cs (16*n+k)

end Vive.C.Hexadecimal
