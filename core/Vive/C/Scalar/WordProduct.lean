-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution

/-! The unsigned word-product helper converts both arguments to
uint64_t before forming the full 128-bit product. The two fields
contain its high and low halves. -/
namespace Vive.C.Scalar.WordProduct

def full (x y : Expr) := Expr.binary .mul (.cast .uwide (.cast .u64 x)) (.cast .u64 y)

def high (product : Expr) := Expr.cast .u64 (.binary .shr product (.literal .int 64))
def low (product : Expr) := Expr.cast .u64 product

def field? (name : String) (product : Expr) : Option Expr :=
  match name with
  | "hi" => some (high product)
  | "lo" => some (low product)
  | _ => none

end Vive.C.Scalar.WordProduct
