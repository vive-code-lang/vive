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

abbrev Key := String × WordWidth

/-- Retain the full identifier, including the translation-unit prefix.
    Each distinct helper body only needs to be linked once per worker. -/
def candidate : Token → Tokens → Option Key
  | .name name, .symbol "(" :: _ => (width? name).map (name,·)
  | _,_ => none

local instance : BEq Key := instBEqOfDecidableEq

def add (uses : List Key) : Option Key → List Key
  | none => uses
  | some id => if id ∈ uses then uses else id :: uses

def collect : Tokens → List Key → List Key
  | [],uses => uses
  | t :: rest,uses => collect rest (add uses (candidate t rest))

def body (ts : Tokens) := ts.dropWhile (· != .symbol "{")

def references (ts : Tokens) := collect (body ts) []

end Vive.C.Scalar.SignedShift
