-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Operands

namespace Vive.Core.Check

private def domain (t : Ty) : Result IntDomain :=
  t.intDomain?.elim (.error s!"expected an integer, found {t.spelling}") .ok

def intLiteral? (s : String) : Result (Option Int) := do
  if s.startsWith "-" then return decimalInt? s
  return (← wordLiteral? s).map (Int.ofNat ·.toNat)

/-- Slot operands agree exactly. Literal operands have the selected integer
    representation. Only direct assignment must also satisfy its refinement. -/
def resolveInteger (scope : OperandScope) (op : IntFn) (out : String) (args : List String) : Result Op := do
  let i ← scope.index out
  let target := (scope.slot i).ty
  let dst ← if op.compares then do
    expectTy (scope.slot i) .boolean
    pure IntDomain.word
  else domain target
  unless args.length == (if op.unary then 1 else 2) do throw "wrong integer operand count"
  let source ← if op.compares || op == .cast || op == .bits then do
    let some name := args.find? fun n => (scope.index n).isOk
      | throw "expected an integer slot"
    pure (scope.slot (← scope.index name)).ty
  else pure target
  let src ← domain source
  unless op.checked || op == .set || dst.unrestricted do
    throw "bit operations require an unrestricted integer result"
  let operands : List Arg ← args.mapM fun a => do
    if let some n ← intLiteral? a then
      let allowed := if op == .set then dst else .full src.rep
      unless allowed.contains n do throw s!"'{a}' is outside {allowed.spelling}"
      return .lit (intWord n)
    return .reg (← scope.typed a source)
  return .scalar i (.integer ⟨op,src.rep,dst⟩ operands.head! (operands[1]?.getD (.lit 0)))

end Vive.Core.Check
