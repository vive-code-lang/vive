-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Instructions
import Vive.Core.Tabulate

namespace Vive.Core.Native

/-- Products exposed as C structs wrap each field in an anonymous union.
    An inline array has a single data member. Read the integral leaves
    in the same order as the reference value. -/
private partial def rowLiteral (shape : IntegralShape) (words : Array UInt64) (start : Nat) :
    String × Nat := Id.run do
  let mut fields := []
  let mut next := start
  match shape with
  | .scalar rep =>
    let n := rep.decode words[start]!
    let text := if -2147483647 ≤ n && n ≤ 2147483647 then toString n else Integer.constant n
    return (text, start+1)
  | .product record items =>
    if items.isEmpty then return ("{0}",next)
    for item in items do
      let (cell,stop) := rowLiteral item words next
      fields := (if record.reprC then "{" ++ cell ++ "}" else cell) :: fields
      next := stop
    return ("{" ++ String.intercalate "," fields.reverse ++ "}", next)
  | .array size elem =>
    for _ in [:size] do
      let (cell,stop) := rowLiteral elem words next
      fields := cell :: fields
      next := stop
    return ("{{" ++ String.intercalate "," fields.reverse ++ "}}", next)

def Emitter.tabulation (e : Emitter) (tableWords : TableReader) : Result (List String) := do
  if e.debugInfo.any (·.stepping) then return []
  let some spec := e.proc.decl.tabulate | return []
  let words ← tableWords e.proc.decl.name spec
  let ordinal := e.place 0
  let (decl,target) ← match spec.width with
    | some width => pure (Instructions.tableDeclaration words width,ordinal)
    | none => do
      let ty := e.proc.decl.args[1]!.ty
      let some shape := IntegralShape.ofType? e.graph.records ty | throw "expected integral table result"
      let mut rows := []
      let mut start := 0
      for _ in [:spec.count] do
        let (text,next) := rowLiteral shape words start
        rows := text :: rows
        start := next
      let objects := String.intercalate ",\n" rows.reverse
      pure ("static const " ++ e.layout.ctype ty ++ " table[] = {\n" ++ objects ++ "\n};", "(*" ++ e.formal 1 ++ ")")
  -- A negative signed ordinal must reach the original checked body.
  let key := if e.proc.decl.args[0]!.ty.intDomain?.any (·.rep.signed) then "(uint64_t)" ++ ordinal else ordinal
  return ["  " ++ decl, "  if (" ++ key ++ " < UINT64_C(" ++ toString spec.count ++ ")) { " ++
    target ++ " = table[" ++ ordinal ++ "]; return true; }"]

end Vive.Core.Native
