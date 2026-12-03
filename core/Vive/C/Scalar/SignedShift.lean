-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.C.Scalar.Lexer

/-! A signed right-shift call returns a signed value at its declared
    width. After argument conversion, inline the two's-complement
    interpretation and masked shift in the scalar expression model.
    Both generated helper bodies have this meaning. -/
namespace Vive.C.Scalar.SignedShift
open Core.IR (WordWidth)

abbrev unsigned (w : WordWidth) : CType := .fixed ⟨false,w⟩
abbrev signed (w : WordWidth) : CType := .fixed ⟨true,w⟩

def width? (id : String) : Option WordWidth :=
  if id.endsWith "ashr64" then some .u64
  else if id.endsWith "ashr32" then some .u32
  else if id.endsWith "ashr16" then some .u16
  else if id.endsWith "ashr8" then some .u8
  else none

def count (w : WordWidth) (y : Expr) : Expr :=
  .cast .u32 (.binary .band y (.literal .int (w.bits - 1 : Nat)))

def call (w : WordWidth) (x y : Expr) : Expr :=
  .cast (signed w) (.binary .shr (.cast (signed w) (.cast (unsigned w) x)) (count w (.cast .u64 y)))

def word (w : WordWidth) (x y : Expr) :=
  Expr.cast .u64 (call w (.cast (unsigned w) x) y)

end Vive.C.Scalar.SignedShift
