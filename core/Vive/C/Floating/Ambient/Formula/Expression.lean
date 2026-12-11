-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Formula.Check
import Vive.C.Floating.Ambient.Literal
import Vive.C.Floating.Ambient.Primitive
import Vive.IEEE.Ambient.Formula.Program

/-!
# C expressions of a native formula

Read the complete, parenthesized primitive tree from the C token
stream. A named argument must be declared at its positional index
with the required kind. Explicit casts retain the declared source
kind. Library calls check their symbol, result precision, and arity.
Conditionals, predicates and their selected arms retain the C
operator structure. Numeric constants use exact hexadecimal
floating tokens or explicit raw representation loads.
-/

namespace Vive.C.Floating.Ambient.Formula

open IEEE
open Reader

def inputName (i : Nat) := "x" ++ toString i

def inputKind : String → Option InputKind
  | "float" => some (.fp .binary32)
  | "double" => some (.fp .binary64)
  | "int32_t" => some .i32
  | "uint32_t" => some .u32
  | "int64_t" => some .i64
  | "uint64_t" => some .u64
  | _ => none

def resultKind (p : Precision) (ty : String) : Option FormulaResult :=
  if Floating.Parser.castType ty = some p then some .number
  else if ty = "bool" then some .predicate
  else if ty = "uint64_t" then some .integer
  else none

structure Scope where
  precision : Precision
  inputs : List InputKind
  names : Option (List String) := none

def Scope.variable? (s : Scope) (n : String) : Option (InputKind × Nat) := do
  let i ← match s.names with
    | some names => names.findIdx? (· == n)
    | none => do
      let i ← (n.drop 1).toNat?
      guard (inputName i = n)
      pure i
  return (← s.inputs[i]?, i)

private def conditional (child : Read Expression) (make : Expression → Expression → Expression) : Read Expression := do
  let yes ← child
  punct ":"
  return make yes (← child)

private def infix_ (child : Read Expression) : Read Expression := do
  let lhs ← child
  let sym ← symbol
  if sym = "?" then return ← conditional child (.conditional lhs)
  let rhs ← child
  if let some op := arithmetic sym then return .binary op lhs rhs
  if let some cmp := Comparison.ofSymbol? sym then
    if (← get).head? = some (.symbol "?") then
      punct "?"
      return ← conditional child (.select cmp lhs rhs)
    return .compare cmp lhs rhs
  if sym = "&&" then return .logical .conjunction lhs rhs
  if sym = "||" then return .logical .disjunction lhs rhs
  failure

private def converted (s : Scope) : Read Expression := do
  guard ((← paren (named Floating.Parser.castType)) = s.precision)
  let (src,i) ← paren (named s.variable?)
  return .convertInput src i

private def enclosed (s : Scope) (child : Read Expression) : Read Expression := do
  let body ← (do punct "-"; return .neg (← child)) <|>
    (do punct "!"; return .logicalNot (← child)) <|> converted s <|> infix_ child
  punct ")"
  return body

private def raw (p : Precision) : Read Expression := do
  keyword (if p = .binary32 then "UINT32_C" else "UINT64_C")
  let n ← paren number
  guard (n < 2^p.width)
  return .bits n.toUInt64

private def unsuffix? : Precision → String → Option String
  | .binary32, n => if n.endsWith "f" then some (n.dropRight 1) else none
  | .binary64, n => some n

private def call (s : Scope) (f : String) (nextArg : Read Expression) : Read Expression := paren do
  if Floating.Parser.loadType f = some s.precision then return ← raw s.precision
  let some base := unsuffix? s.precision f | failure
  let x ← nextArg
  if let some n := mathIndex? unaryMath base then return .math1 n x
  if let some n := mathIndex? integerMath base then return .mathInteger n x
  punct ","
  if let some n := mathIndex? binaryMath base then return .math2 n x (← nextArg)
  let some n := mathIndex? exponentMath base | failure
  let (.i32,i) ← named s.variable? | failure
  return .mathExponent n x i

def term (scope : Scope) : Nat → Read Expression
  | 0 => failure
  | n+1 => do
    let child := term scope n
    match ← next with
    | .symbol "(" => enclosed scope child
    | .symbol token =>
      let some bits := Literal.read? scope.precision token | failure
      return .bits bits
    | .name "VV_IEEE_EVAL" => paren child
    | .name x =>
      if let some (.fp p,i) := scope.variable? x then
        guard (p = scope.precision)
        return .input i
      call scope x child
    | _ => failure

def formula (s : Scope) : Read (FormulaResult × Expression) := do
  let e ← term s (← get).length
  let some kind := e.resultType.toOption | failure
  return (kind,e)

def checked (s : Scope) (expected : FormulaResult) : Read Expression := do
  let (kind,e) ← formula s
  guard (kind == expected)
  return e

end Vive.C.Floating.Ambient.Formula
