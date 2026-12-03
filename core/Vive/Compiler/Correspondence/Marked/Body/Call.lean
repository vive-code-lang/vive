-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.State

namespace Vive.Compiler.Correspondence.Marked.Body
open Surface (Ty)

private def projected (c : Expression.Source) (site : Surface.Site) (ty : Ty)
    (e : Surface.Provider.EdgePlan) (index : Nat) : Action Datum := do
  if c.types.isResource ty then
    let [pos] := e.outputs.toList | missing "requires one returned owner"
    return .atom (.reply index pos)
  let s ← readResult (scalar c.types e ty)
  let value := s.payload.atom index
  checked site s.bounds value
  return .atom value

private def arguments (positions : List Nat) (sig : Surface.FunctionType) (args : List Datum) :
    Action (List Operand) := do
  unless positions.length == args.length do missing "one actual per formal is required"
  (positions.zip args).zipIdx.mapM fun ((pos, arg), i) => prepare pos (sig.modes[i]?.getD .value) arg

/-- A split provider selects the active payload by its physical exit.
A marked binding installs its duty after this operation succeeds. -/
private def splitCall (c : Expression.Source) (site : Surface.Site) (name : String) (args : List Datum) :
    Action Datum := do
  let (target, p, sig) ← readResult (provider c name)
  let .result good bad := sig.result | missing "requires a Result provider"
  let operands ← arguments p.inputs.toList sig args
  let (i, ok) ← ask target operands
  let payload ← projected c site (if ok then good else bad) (p.edge ok) i
  return .result ok payload

/-- For a helper the raw refusal is a trap. A successful reply may carry
a represented Result, whose tag selects the application outcome. -/
private def valueCall (c : Expression.Source) (site : Surface.Site) (name : String) (args : List Datum) :
    Action Datum := do
  let some sig := c.types.signatures[name]? | missing s!"missing helper signature '{name}'"
  let some target := c.names[name]? | missing s!"missing helper symbol '{name}'"
  let operands ← arguments (List.range sig.params.size) sig args
  let (i, ok) ← ask target operands
  unless ok do leave site .callTrap .trap
  let result := Atom.reply i operands.length
  match sig.result with
  | .result _ _ =>
    let win ← test ⟨.eq, result, .literal 0⟩
    return .result win (.atom (.reply i (operands.length+1)))
  | _ => return .atom result

def call (c : Expression.Source) (site : Surface.Site) (args : List Datum) : Action Datum := do
  let some target := (c.fn.exprs[site.key]?).bind (·.call) | missing "requires a resolved call"
  match target, args with
  | .alternative (.result ..) tag, [value] => return .result (tag == 0) value
  | .convert ty, [value] =>
    let v ← word value
    checked site (← readResult (domain c.types ty)) v
    return .atom v
  | .procedure name, values =>
    if c.providers.contains name then splitCall c site name values
    else valueCall c site name values
  | _, _ => missing "unsupported marked call"

end Vive.Compiler.Correspondence.Marked.Body
