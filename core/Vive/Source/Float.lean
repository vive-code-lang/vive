-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Format

/-! Floating operators shared by constant evaluation, framed arithmetic and
    ambient formula parsing. Each operation also names its Core instruction. -/
namespace Vive.IEEE.Binary

def ofSymbol? : String → Option Binary
  | "+" => some .add | "-" => some .sub
  | "*" => some .mul | "/" => some .div
  | _ => none

def spelling : Binary → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div"

end Vive.IEEE.Binary

namespace Vive.Source

def floatIntrinsicArity? : String → Option Nat
  | "sqrt" => some 1
  | "fma" => some 3
  | _ => none

end Vive.Source
