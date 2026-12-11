-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! Scalar formats and operation tags used by the value IR and IEEE arithmetic. -/
namespace Vive.IEEE

inductive Precision where | binary32 | binary64
  deriving Repr, DecidableEq, Inhabited

def Precision.spelling : Precision → String | .binary32 => "f32" | .binary64 => "f64"

inductive Binary where | add | sub | mul | div
  deriving Repr, Inhabited

def Binary.symbol : Binary → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/"

inductive Comparison where | eq | ne | lt | le | gt | ge
  deriving Repr, Inhabited

def Comparison.symbol : Comparison → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

def Comparison.ofSymbol? : String → Option Comparison
  | "==" => some .eq | "!=" => some .ne | "<" => some .lt | "<=" => some .le
  | ">" => some .gt | ">=" => some .ge | _ => none

end Vive.IEEE
