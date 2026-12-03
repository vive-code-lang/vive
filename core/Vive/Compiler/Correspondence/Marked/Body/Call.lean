-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Body.Aggregate
import Vive.Compiler.Correspondence.Marked.Body.Operand

namespace Vive.Compiler.Correspondence.Marked.Body
open Surface (Ty)

private def projected (c : Expression.Source) (site : Surface.Site) (ty : Ty)
    (e : Surface.Provider.EdgePlan) (index : Nat) : Action Datum := do
  if c.types.isResource ty then
    let [pos] := e.outputs.toList | missing "requires one returned owner"
    return ← receive c site.key ty (.reply index pos)
  if !c.types.isScalar ty then
    let data ← decode c.types ty (e.outputs.toList.map (Atom.reply index))
    inspect c.types site ty data
    return data
  let s ← readResult (scalar c.types e ty)
  let value := s.payload.atom index
  checked site s.bounds value
  return .atom value

private def arguments (types : Surface.TypeEnv) (sig : Surface.FunctionType) (args : List Datum)
    (mapping : Option (List Nat) := none) : Action (List Operand) := do
  unless sig.params.size == args.length do missing "one actual per formal is required"
  let mut inputs := []
  for (((_, ty), arg), i) in (sig.params.toList.zip args).zipIdx do
    let mode := sig.modes[i]?.getD .value
    if types.isResource ty && !(arg matches .owner .. | .grant .. | .resident ..) then
      missing "resource operand requires a live binding"
    let fields ← match arg with
      | .owner .. | .grant .. | .resident .. | .window .. => pure [arg]
      | _ => (·.map Datum.atom) <$> lanes types ty arg
    inputs := inputs ++ fields.map (ty, mode, ·)
  let positions := mapping.getD (List.range inputs.length)
  unless positions.length == inputs.length do missing "call argument layout differs"
  (positions.zip inputs).mapM fun (pos, ty, mode, value) => prepare pos ty mode value

/-- A provider stores its variant in the declared order of its Core
cases. Transfer each active scalar into the matching Surface case by
name, in that declaration's own order. -/
private def storedValue (c : Expression.Source) (site : Surface.Site) (ty : Ty)
    (st : Surface.Provider.StoredVariant) (i : Nat) : Action Datum := do
  let .named carrier _ := st.ty | missing "requires a nominal stored variant"
  let some decl := (← current).records.find? (·.name == carrier) | missing s!"missing carrier '{carrier}'"
  let value := Atom.reply i st.slot
  for ((label, fields), ordinal) in (c.types.alternatives ty).zipIdx do
    let some position := decl.cases.findIdx? (·.1 == label) | missing s!"missing stored case '{label}'"
    if ← test (Test.tag value position) then
      let mut args := []
      for (field, n) in fields.zipIdx do
        let v := Atom.field value (1+n)
        checked site (← readResult (domain c.types field)) v
        args := .atom v :: args
      return ← variant c.types ty ordinal args.reverse
  missing "the stored variant has no matching tag"

private def byReference (positions : Array Nat) (arg : Operand) :=
  if positions.contains arg.actual.slot then
    {arg with actual := {arg.actual with value := .reference arg.actual.value}, temporary := true}
  else arg

/-- A split provider selects the active payload by its physical exit.
A marked binding installs its duty after this operation succeeds. -/
private def splitCall (c : Expression.Source) (site : Surface.Site) (name : String) (args : List Datum) :
    Action Datum := do
  let (target, p, sig) ← readResult (provider c name)
  let operands ← arguments c.types sig args (some p.inputs.toList)
  let (i, ok) ← ask target (operands.map (byReference p.wordViews)) (p.resident.map (·.reference))
  if let some loan := p.resident then
    if ok then return .result true (← resident site.key i operands loan)
  if let some stored := p.stored then
    unless ok do leave site .callTrap .trap
    return ← storedValue c site sig.result stored i
  let .result good bad := sig.result | missing "requires a Result provider"
  let payload ← projected c site (if ok then good else bad) (p.edge ok) i
  return .result ok payload

/-- For a helper the raw refusal is a trap. A successful reply may carry
a represented Result, whose tag selects the application outcome. -/
private def valueCall (c : Expression.Source) (site : Surface.Site) (name : String) (args : List Datum) :
    Action Datum := do
  let some sig := c.types.signatures[name]? | missing s!"missing helper signature '{name}'"
  let some target := c.names[name]? | missing s!"missing helper symbol '{name}'"
  let operands ← arguments c.types sig args
  let (i, ok) ← ask target operands
  unless ok do leave site .callTrap .trap
  if c.types.isResource sig.result then return ← receive c site.key sig.result (.reply i operands.length)
  if let .result good bad := sig.result then
    if c.types.isResource good || c.types.isResource bad then
      let carrier := Atom.reply i operands.length
      let payload := Atom.field carrier 1
      let bit ← test (Test.tag carrier 0)
      if !bit then
        unless ← test (Test.tag carrier 1) do missing "invalid owner result tag"
      let ty := if bit then good else bad
      if c.types.isResource ty then return .result bit (← receive c site.key ty payload)
      checked site (← readResult (domain c.types ty)) payload
      return .result bit (.atom payload)
  let n ← width c.types sig.result
  let values := (List.range' operands.length n).map (Atom.reply i)
  -- A represented Result can be forwarded without inspecting its tag.
  -- Match and propagation open it when the source selects an exit.
  if sig.result matches .result .. then return .packed sig.result values
  decode c.types sig.result values

def call (c : Expression.Source) (site : Surface.Site) (args : List Datum) : Action Datum := do
  let some target := (c.fn.exprs[site.key]?).bind (·.call) | missing "requires a resolved call"
  match target, args with
  | .alternative (.result ..) tag, [value] => return .result (tag == 0) value
  | .alternative ty tag, values => variant c.types ty tag values
  | .record ty, values => record c.types ty values
  | .convert ty, [value] =>
    let v ← word value
    checked site (← readResult (domain c.types ty)) v
    return .atom v
  | .procedure name, values =>
    if c.providers.contains name then splitCall c site name values
    else valueCall c site name values
  | _, _ => missing "unsupported marked call"

end Vive.Compiler.Correspondence.Marked.Body
