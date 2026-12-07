-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Model
import Vive.C.Scalar.Parser

/-!
# Reading a strict floating C statement

`parseFragment` consumes the actual assignment, optional guard and
final jump. The expression reader checks the input and result widths
on each bitcast. It distinguishes operator tokens, both square-root
macro families, fused library calls, and casts from integers or other
precisions. Integer expressions and lvalues use the shared C parser.

The preprocessor provides the standard exact-width integer macros
and the bitcast and square-root helpers from the included runtime
header. The fragment reader assigns UINT32_MAX its unsigned 32-bit
type and value.
-/

namespace Vive.C.Floating

open IEEE (Precision)
open Scalar (Tokens Expr)
namespace Parser

/-- The target's uint32_t has the rank of unsigned int. -/
def expandLimits (tokens : Tokens) : Tokens :=
  tokens.flatMap fun
    | .name "UINT32_MAX" => [.symbol "(", .symbol "(", .name "uint32_t", .symbol ")", .number 4294967295, .symbol ")"]
    | t => [t]

def loadType : String → Option Precision
  | "vv_ieee_f32" => some .binary32
  | "vv_ieee_f64" => some .binary64
  | _ => none

def bitsType : String → Option Precision
  | "vv_ieee_bits32" => some .binary32
  | "vv_ieee_bits64" => some .binary64
  | _ => none

def castType : String → Option Precision
  | "float" => some .binary32
  | "double" => some .binary64
  | _ => none

def root : String → Option (Precision × Bool)
  | "VV_IEEE_SQRT32" => some (.binary32, false)
  | "VV_IEEE_SQRT64" => some (.binary64, false)
  | "VV_IEEE_DOMAIN_SQRT32" => some (.binary32, true)
  | "VV_IEEE_DOMAIN_SQRT64" => some (.binary64, true)
  | _ => none

def fused : String → Option Precision
  | "fmaf" => some .binary32
  | "fma" => some .binary64
  | _ => none

def operator : String → Option Scalar.Binary
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | "/" => some .div
  | _ => none

/-- An evaluation barrier preserves the value and type of its operand. -/
private def issued (read : Tokens → Option (α × Tokens)) : Tokens → Option (α × Tokens)
  | .name "VV_IEEE_EVAL" :: .symbol "(" :: ts | .name "VV_IEEE_TRAPPING" :: .symbol "(" :: ts => do
    let (x, .symbol ")" :: rest) ← read ts | none
    return (x,rest)
  | ts => read ts

private def input := issued (Scalar.Parser.expression {})

private def load : Tokens → Option (Precision × Expr × Tokens)
  | .name name :: .symbol "(" :: ts => do
    let p ← loadType name
    let (x, .symbol ")" :: rest) ← input ts | none
    return (p, x, rest)
  | _ => none

private def operand (p : Precision) (ts : Tokens) : Option (Expr × Tokens) := do
  let (q, x, rest) ← load ts
  guard (p = q)
  return (x, rest)

-- A leading cast binds to the cast-expression immediately following it.
private def castOperand : Expr → Bool
  | .load .. | .literal .. => true
  | .cast _ x => castOperand x
  | _ => false

private def calculation (p : Precision) (ts : Tokens) : Option (Calculation × Tokens) := do
  if let .symbol "(" :: .name ty :: .symbol ")" :: rest := ts then
    guard (castType ty = some p)
    if let some (q, x, tail) := load rest then return (.convert q x, tail)
    let (x, tail) ← input rest
    guard (castOperand x)
    return (.ofInt x, tail)
  if let .name name :: .symbol "(" :: rest := ts then
    if let some (q, domain) := root name then
      guard (p = q)
      let (x, .symbol ")" :: tail) ← operand p rest | none
      return (.sqrt domain x, tail)
    if fused name = some p then
      let (x, .symbol "," :: tail) ← operand p rest | none
      let (y, .symbol "," :: tail) ← operand p tail | none
      let (z, .symbol ")" :: tail) ← operand p tail | none
      return (.fma x y z, tail)
  let (x, .symbol sign :: tail) ← operand p ts | none
  let op ← operator sign
  let (y, tail) ← operand p tail
  return (.binary op x y, tail)

private def formula (ts : Tokens) : Option (Formula × Tokens) := do
  if let .name name :: .symbol "(" :: rest := ts then
    if let some p := bitsType name then
      let (op, .symbol ")" :: tail) ← calculation p rest | none
      return (.bits p op, tail)
  let (value, tail) ← Scalar.Parser.expression {} ts
  return (.integer value, tail)

def branch : Tokens → Option (Option (Expr × String) × Tokens)
  | .name "if" :: .symbol "(" :: ts => do
    let (test, .symbol ")" :: rest) ← Scalar.Parser.expression {} ts | none
    let (label, tail) ← Scalar.Parser.jump rest
    return (some (test, label), tail)
  | ts => some (none, ts)

def fragment (ts : Tokens) : Option (Fragment × Tokens) := do
  let (condition, ts) ← branch ts
  let (.outer dst, .symbol "=" :: ts) ← Scalar.Parser.object {} ts | none
  let (rhs, .symbol ";" :: ts) ← issued formula ts | none
  let (label, rest) ← Scalar.Parser.jump ts
  return (⟨condition, dst, rhs, label⟩, rest)

def parseFragment (text : String) : Option Fragment := do
  let (block, []) ← fragment (expandLimits (← Scalar.Lexer.tokenize text)) | none
  return block

end Parser

def execText (text : String) (host : Platform) (addr : Scalar.Address) (store : Scalar.Store) : Option Scalar.Exit :=
  (Parser.parseFragment text).bind (·.exec host addr store)

end Vive.C.Floating
