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

inductive FloatIntrinsic where
  | sqrt | fma

def FloatIntrinsic.ofName? : String → Option FloatIntrinsic
  | "sqrt" => some .sqrt
  | "fma" => some .fma
  | _ => none

def FloatIntrinsic.arity : FloatIntrinsic → Nat
  | .sqrt => 1
  | .fma => 3

end Vive.Source
