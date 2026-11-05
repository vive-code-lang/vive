import Vive.Core.Check.Dispatch
import Vive.Core.Check.Capabilities
import Vive.Core.ByteMap
import Vive.Core.Check.Flow
import Vive.Core.Check.LoanLiveness
import Vive.Core.Check.PlaceOperands
import Vive.Core.Check.MatchCalls
import Vive.Core.Check.Resolve
import Vive.Core.ExclusiveSlices
import Vive.Core.ScalarInputs
import Vive.Core.ScalarOutputs
import Vive.Core.Requirements
import Vive.Core.TableCheck
import Vive.Core.Methods
import Vive.Core.KeyLower.Concrete
import Vive.Core.AdmissionInstances

/-! Check element procedures once, with the element type abstract. Each edge of a
    fallible move carries its own ownership state; a caller applies exactly the
    signature checked at the callee's returns. -/
namespace Vive.Core

open Check

private def sourceRequirements (a : ExclusiveSlices.Authored) (scope : ProcedureScope)
    (rows : Requirements.Table) : Requirements.Table :=
  let names := a.scope.procs.filterMap fun d => (a.target? scope d.name).map (d.name, ·)
  let sourceNames := Std.HashMap.ofList (names.map Prod.swap)
  let sourceName := fun n => sourceNames[n]?.getD n
  names.foldl (init := {}) fun out (source, checked) => match rows[checked]? with
    | some row => out.insert source (row.map (·.rename sourceName))
    | none => out

private def checkBindings (p : Program) (rechecking : Bool)
    (finish : ProcedureScope → MethodTable → Checked → (Unit → Requirements.Table) → α) : Result α := do
  -- Child windows come only from checked split lowering, including for
  -- programmatic input. A map's definition is its canonical loop.
  let sources ← p.procs.mapM fun source => do
    let d := if rechecking then source else {source with
      childWindows := [], stagedResults := []
      args := source.args.map fun s => {s with placeHome := none}
      locals := source.locals.map fun s => {s with placeHome := none} }
    match d.byteMap with
    | some spec =>
      if d.floatFamily then pure d
      else pure (spec.elaborate d.name d.origin d.location d.isPrivate)
    | none => atSource d.location (ValueInputs.expand d)
  let (p, workers, authored, residents) ← ExclusiveSlices.lower {p with procs := sources}
  let scope ← ProcedureScope.bind p.procs
  -- Generated names are fresh across every input declaration and call token.
  -- Expose only these private workers while resolving the synthesized bodies.
  let bodyCalls := {scope with publics := workers.foldl (fun names (d : Proc) => names.insert d.name d) scope.publics}
  -- Private names are assigned after all generated workers enter the program.
  let residentEdits ← residents.mapM fun (worker, edit) => do
    let target ← bodyCalls.resolve worker.origin edit.target
    pure (worker.name, {edit with target := target.name})
  let mut bodies := []
  for d in scope.procs do
    if d.floatFamily then
      for body in ← Check.floatImplementations scope d do bodies := body :: bodies
    else if let some spec := d.byteMap then
      let mapper ← atSource d.location (scope.resolve d.origin spec.mapper "map procedure")
      bodies := { d with byteMap := some { spec with mapper := mapper.name } } :: bodies
    else
      bodies := d :: bodies
  let p : Program := { p with procs := bodies.reverse }
  let records ← Check.checkDeclarations p
  let sourceScope := (authored.map (·.scope)).getD scope
  let sourceMethods ← Methods.link p sourceScope
  let methods ← match authored with
    | none => pure sourceMethods
    | some source => source.linkMethods scope sourceMethods
  -- Resolve each body once. Retain errors in declaration order while making
  -- the actual exits of a later callee available to an earlier caller.
  let callees := Std.HashMap.ofList (p.procs.map fun q => (q.name,q))
  let resolved := p.procs.map fun d => show Result (Proc × Array Instr × Proc) from do
    if d.nativeLeaf.isSome || d.isMethod then
      return (d, #[], d)
    let d ← Check.dispatch bodyCalls d
    let (d, matchResults) ← matchCalls p.records bodyCalls d
    let (d, places) ← PlaceOperands.prepare p.records bodyCalls d matchResults
    let d ← ScalarInputs.expandLiterals d
    let d ← ScalarOutputs.expand bodyCalls d
    let sourceSize := d.body.size -- success cannot fall through into an appended refusal
    let d := Check.expandRefusals d
    let resolvedUses := Slot.resolveUses p.records
    let d := {d with args := d.args.map resolvedUses, locals := d.locals.map resolvedUses}
    let body := ValueInputs.bodyScope d
    let projected := body.locals.any (FieldProjection.isActual ·.name)
    let mut code := #[]
    for h : pc in [:d.body.size] do
      let line := d.body[pc]
      let ins ← atSource line.location (resolveLine p bodyCalls methods body sourceSize pc line)
      if let .step op .. := ins then
        if projected && !["read place","borrow place","ref.word"].contains (line.words.headD "") then
          let bad := op.foldOperands none (fun found role i =>
            if (role matches .write | .update | .take) && FieldProjection.isActual (slotAt body i).name then
              some (slotAt body i).name else found) (fun f _ => f)
          if let some field := bad then throw s!"{line.location}: {field} is read-only"
      code := code.push ins
    let (placed, graph) := PlaceOperands.lower places bodyCalls d code
    return (placed, graph, body)
  let mut withoutErr : Std.HashSet String := {}
  for result in resolved do
    if let .ok (decl, code, _) := result then
      if !code.isEmpty && !code.any (fun ins => ins matches .ret false) then
        withoutErr := withoutErr.insert decl.name
  let signatures := SSA.signatures p.procs
  let procs ← resolved.mapM fun result => do
    let (decl, code, body) ← result
    if decl.nativeLeaf.isSome || decl.isMethod then return CheckedProc.ofCode decl code #[] #[] signatures
    let (decl,code) := LoanLiveness.elaborate callees withoutErr decl code
    let (unwind, occupied, implicitForgets) ← Check.flow p {body with body := decl.body} code withoutErr
    return {(CheckedProc.ofCode decl code unwind occupied signatures) with implicitForgets}
  let checked := ByteLiterals.intern { records, procs, methods, residentEdits }
  let specialized := methods.any (·.2.hasDefault)
  unless specialized do ScalarInputs.checkCalls checked p.procs
  finiteNativeInstantiations checked
  let instances ← checked.methodInstances
  let (safety, instances) ← if specialized then do
    Requirements.checkInstances checked instances
    let (safety, visits, sources) ← AdmissionInstances.prepare checked instances p.procs
    ScalarInputs.checkCalls safety sources
    pure (safety, visits)
  else pure (checked, instances)
  let requirements ← Requirements.infer safety instances
  checkTables checked
  Capabilities.check checked
  return finish sourceScope sourceMethods checked fun () =>
    authored.elim requirements fun a => sourceRequirements a scope requirements

/-- A source program earns all child bounds during exclusive-slice lowering. -/
def withCheckedBindings (p : Program) (finish : ProcedureScope → MethodTable → Checked → α) : Result α :=
  checkBindings p false fun scope methods checked _ => finish scope methods checked

/-- Declaration tools receive the requirements inferred during the same admission. -/
def withRequirements (p : Program) (finish : ProcedureScope → MethodTable → Checked → Requirements.Table → α) :
    Result α := checkBindings p false fun scope methods checked rows => finish scope methods checked (rows ())

/-- Concrete instances retain the certified bounds of the checked bodies from
    which their instructions were rebuilt. User input cannot construct an image. -/
def KeyLower.ConcreteImage.recheck (image : KeyLower.ConcreteImage) : Result Checked :=
  checkBindings image.program true fun _ _ checked _ => checked

/-- Use the source name bindings and checked program from the same check. -/
def withChecked (p : Program) (finish : ProcedureScope → Checked → α) : Result α :=
  withCheckedBindings p fun scope _ checked => finish scope checked

/-- Check source programs before native specialization. Primitive move/failure
    semantics and explicitly declared foreign ABI/exit/no-unwind summaries
    are trusted; foreign declarations do not have a checked implementation. -/
def check (p : Program) : Result Checked := withChecked p fun _ checked => checked

end Vive.Core
