-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Decode

/-!
# Hexadecimal digits in C numeric literals

Accumulate in unbounded integers, checking each digit before
multiplying the previous prefix by sixteen.
-/

namespace Vive.C.Hexadecimal

def digits? : List Char → Nat → Option Nat
  | [], n => some n
  | c::cs, n => (Core.ByteLiterals.hex c).bind fun k => digits? cs (16*n+k)

end Vive.C.Hexadecimal
