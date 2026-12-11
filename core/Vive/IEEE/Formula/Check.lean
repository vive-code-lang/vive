-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Formula

/-! Check the result of a formula and the positional inputs shared by a group. -/
namespace Vive.IEEE

/-- A predicate is a boolean at the native ABI and a zero-or-one Core word.
    Keep implicit C conversions out of the checked expression language. -/
def Expression.resultType : Expression → Except String FormulaResult
  | .input _ | .bits _ | .convertInput .. => pure .number
  | .mathInteger _ a => do
    unless (← a.resultType) == .number do throw "expected a floating operand"
    return .integer
  | .neg a | .math1 _ a | .mathExponent _ a _ => do
    unless (← a.resultType) == .number do throw "expected a floating operand"
    return .number
  | .binary _ a b | .math2 _ a b => do
    unless (← a.resultType) == .number && (← b.resultType) == .number do
      throw "expected floating operands"
    return .number
  | .compare _ a b => do
    unless (← a.resultType) == .number && (← b.resultType) == .number do
      throw "expected floating comparison operands"
    return .predicate
  | .logical _ a b => do
    unless (← a.resultType) == .predicate && (← b.resultType) == .predicate do
      throw "expected predicate operands"
    return .predicate
  | .logicalNot a => do
    unless (← a.resultType) == .predicate do throw "expected a predicate operand"
    return .predicate
  | .select _ a b yes no => do
    unless (← a.resultType) == .number && (← b.resultType) == .number do
      throw "expected floating comparison operands"
    let result ← yes.resultType
    unless (← no.resultType) == result do throw "select alternatives must have the same scalar type"
    return result
  | .conditional c yes no => do
    unless (← c.resultType) == .predicate do throw "expected a predicate in select"
    let result ← yes.resultType
    unless (← no.resultType) == result do throw "select alternatives must have the same scalar type"
    return result

private def Expression.bindings (p : Precision) (e : Expression) : List (Nat × InputKind) := collect e []
where
  collect : Expression → List (Nat × InputKind) → List (Nat × InputKind)
    | .input i, acc => (i,.fp p) :: acc
    | .convertInput source i, acc => (i,source) :: acc
    | .mathExponent _ a i, acc => collect a ((i,.i32) :: acc)
    | .bits _, acc => acc
    | .neg a, acc | .math1 _ a, acc | .mathInteger _ a, acc | .logicalNot a, acc => collect a acc
    | .binary _ a b, acc | .math2 _ a b, acc | .compare _ a b, acc | .logical _ a b, acc => collect a (collect b acc)
    | .select _ a b yes no, acc => collect a (collect b (collect yes (collect no acc)))
    | .conditional c yes no, acc => collect c (collect yes (collect no acc))

def Expression.argumentKinds (p : Precision) (first : Expression) (rest : List Expression := []) :
    Except String (Array InputKind) := do
  let uses := (first :: rest).flatMap (·.bindings p)
  let gap := "ambient expression inputs must be numbered consecutively from x0"
  let mut slots := Array.replicate uses.length (none : Option InputKind)
  for (i,kind) in uses do
    if i >= slots.size then throw gap
    if let some known := slots[i]! then
      if known != kind then throw s!"ambient input x{i} has conflicting scalar types"
    else slots := slots.set! i (some kind)
  let mut result := #[]
  for i in [:slots.size] do
    if let some kind := slots[i]! then
      unless i == result.size do throw gap
      result := result.push kind
  return result

end Vive.IEEE
