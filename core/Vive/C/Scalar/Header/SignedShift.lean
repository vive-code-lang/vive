-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header
import Vive.C.Scalar.SignedShift

/-! Read the active signed shift body. Its declaration fixes the two
    parameter conversions and the return type. The memcpy form
    copies all representation bits between corresponding unsigned
    and signed types. The alternative uses the complemented magnitude. -/
namespace Vive.C.Scalar.SignedShift
open Core.IR (WordWidth)
open Header (Bindings environment)

inductive Implementation where
  | native (result : Expr)
  | portable (condition yes no : Expr)
  deriving DecidableEq, Repr

structure Function where
  masked : Expr
  body : Implementation
  deriving DecidableEq, Repr

def arguments (w : WordWidth) (x y : Int) : Bindings :=
  [("bits",converted (unsigned w) x),("amount",converted .u64 y)]

def Implementation.eval (w : WordWidth) (values : Bindings) (code : Implementation) : Option Number :=
  match code with
  | .native result => do
    let bits ← values.lookup "bits"
    let value := converted (signed w) bits.val
    result.eval (environment (("value",value) :: values))
  | .portable cond yes no => do
    let b ← cond.eval (environment values)
    (if b.val = 0 then no else yes).eval (environment values)

def Function.apply (w : WordWidth) (fn : Function) (x y : Int) : Option Number := do
  let values := arguments w x y
  let amount ← fn.masked.eval (environment values)
  let r ← fn.body.eval w (("k",converted .u32 amount.val) :: values)
  return converted (signed w) r.val

namespace Parser

def profile (native : Bool) : String → Option Bool
  | "#if !defined(VV_SIGNED_PORTABLE) && (defined(__clang__) || defined(__GNUC__)) && ((-2 >> 1) == -1)" => some native
  | _ => none

/-- Resolve the exact-width limit macro in the positive branch and
    the target's unsigned int spelling in the count cast. -/
def macroToken (w : WordWidth) : Token → Token
  | .name "unsigned" => .name "uint32_t"
  | .name name => if name == s!"INT{w.bits}_MAX" then .number (2^(w.bits-1)-1) else .name name
  | t => t

open Read (named skip after accept arg)

private def implementation (w : WordWidth) : Read Implementation := do
  if ← accept "if (" then
    let test ← Scalar.Parser.expression {}
    let yes ← arg ") return"
    return .portable test yes (← arg "; return")
  guard (CType.parse? (← named) == some (signed w))
  return .native (← arg "value; (memcpy)(&value, &bits, sizeof value); return")

def read (native : Bool) (name : String) (w : WordWidth) (text : String) : Option Function := do
  let source ← Header.activeText (profile native) text
  Read.complete (do
    let ty ← after "static inline" named
    Read.equal named name
    let param ← after "(" named
    guard (CType.parse? ty == some (signed w) && CType.parse? param == some (unsigned w))
    skip "bits, uint64_t amount) { const unsigned k ="
    modify (List.map (macroToken w))
    let value ← Scalar.Parser.expression {}
    let impl ← after ";" (implementation w)
    skip "; }"
    return ⟨value,impl⟩) (← Lexer.tokenize source)

end Parser

def load (name : String) := Expr.load (.outer (.name name))
def limit (w : WordWidth) := Expr.literal (if w == .u64 then .i64 else .int) (signed w).upper
def positive (w : WordWidth) := Expr.binary .le (load "bits") (limit w)
def invert (w : WordWidth) := Expr.cast (unsigned w) (.unary .invert (load "bits"))
def shifted (w : WordWidth) (x : Expr) := Expr.cast (signed w) (.binary .shr x (load "k"))
def negative (w : WordWidth) :=
  Expr.binary .sub (.unary .negate (.literal .int 1)) (shifted w (invert w))

def expected (w : WordWidth) (native : Bool) : Function :=
  ⟨count w (load "amount"),if native then .native (.binary .shr (load "value") (load "k"))
    else .portable (positive w) (shifted w (load "bits")) (negative w)⟩

abbrev Matches (name : String) (w : WordWidth) (text : String) :=
  Parser.read true name w text = some (expected w true) ∧ Parser.read false name w text = some (expected w false)

end Vive.C.Scalar.SignedShift
