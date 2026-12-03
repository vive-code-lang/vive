import Vive.Core.Requirements.Structural
import Vive.Core.SSA.Build
import Vive.Core.Check.Admission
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
import Vive.Core.Check.Elaboration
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

structure Admission.Prepared where
  sourceScope : ProcedureScope
  sourceMethods : MethodTable
  checked : Checked
  sources : List Proc
  project : Requirements.Table → Requirements.Table
  rows : List Admission.Row
  slices : List SliceInterface

def Admission.prepareBindings (p : Program) (rechecking : Bool)
    (imports : Admission.Imports) (memo : Option Admission.Memo)
    (excludedFaults : Std.HashSet String) : Result Admission.Prepared := do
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
  let headers := imports.members.map (·.signature)
  let p ← Check.parallelProviders {p with procs := sources} headers
  let (p, workers, authored, residents) ← ExclusiveSlices.lower p headers imports.slices ((memo.map (·.package)).getD "")
  let localScope ← ProcedureScope.bind p.procs memo.isSome
  let scope ← localScope.addImports headers
  -- Generated names are fresh across every input declaration and call token.
  -- Expose only these private workers while resolving the synthesized bodies.
  let published := workers.foldl (fun names (d : Proc) => names.insert d.name (scope.locals.getD (d.origin,d.name) d)) scope.publics
  let published := ((authored.map (·.importedNames)).getD []).foldl (init := published) fun names (alias,target) =>
    (imports.members.find? (·.signature.name == target)).elim names fun m => names.insert alias m.signature
  let bodyCalls := {scope with publics := published}
  -- Private names are assigned after all generated workers enter the program.
  let residentEdits ← residents.mapM fun (worker, edit) => do
    let target ← bodyCalls.resolve worker.origin edit.target
    pure ((scope.locals.getD (worker.origin,worker.name) worker).name, {edit with target := target.name})
  let mut bodies := []
  for d in localScope.procs do
    if d.floatFamily then
      for body in ← Check.floatImplementations scope d do bodies := body :: bodies
    else if let some (name,types) := d.callback then
      let target ← atSource d.location (scope.resolve d.origin name "callback")
      let types ← if !types.isEmpty || target.params.isEmpty then pure types else do
        let some actual := d.args.head? | throw "missing callback context"
        let some formal := target.args.head? | throw "missing callback receiver"
        let bindings ← inferCallBinding name [] formal.ty actual.ty
        inferredCallTypes name target.params bindings
      bodies := {d with callback := some (target.name,types)} :: bodies
    else if let some spec := d.byteMap then
      let mapper ← atSource d.location (scope.resolve d.origin spec.mapper "map procedure")
      bodies := { d with byteMap := some { spec with mapper := mapper.name } } :: bodies
    else
      bodies := d :: bodies
  let localBodies := bodies.reverse
  let p : Program := { p with procs := localBodies ++ headers }
  let records ← Check.checkDeclarations p (some localBodies) rechecking
  let sourceScope := (authored.map (·.scope)).getD scope
  let sourceMethods ← Methods.link p sourceScope imports.methods
  let methods ← match authored with
    | none => pure sourceMethods
    | some source => source.linkMethods scope sourceMethods
  -- Resolve each body once. Retain errors in declaration order while making
  -- the actual exits of a later callee available to an earlier caller.
  let callees := Std.HashMap.ofList (p.procs.map fun q => (q.name,q))
  let resolved := localBodies.map fun d => show Result (Proc × Array Instr × Proc) from do
    if d.nativeLeaf.isSome || d.isMethod then
      if let some (n,ts) := d.callback then
        if let some target := methods.target? n ts then
          let d := {d with callback := some (target,[])}
          return (d,#[],d)
      return (d, #[], d)
    let d ← Check.dispatch bodyCalls d
    let (d, matchResults) ← matchCalls p.records bodyCalls d
    let prepared ← Elaboration.prepare p bodyCalls methods d matchResults
    let d := prepared.decl
    let sourceSize := d.body.size -- success cannot fall through into an appended refusal
    let d := Check.expandRefusals d
    let resolvedUses := Slot.resolveUses p.records
    let d := {d with args := d.args.map resolvedUses, locals := d.locals.map resolvedUses}
    let body := ValueInputs.bodyScope d
    let projected := body.locals.any (FieldProjection.isActual ·.name)
    let operands := Check.OperandScope.ofProc body
    let labels := body.labels.foldr (fun (name,pc) table => table.insert name pc) ({} : Std.HashMap String Nat)
    let mut code := #[]
    for h : pc in [:d.body.size] do
      let line := d.body[pc]
      let ins ← atStatement bodyCalls d.origin line (resolveLine p operands labels sourceSize pc line (prepared.callAt pc))
      if let .step op .. := ins then
        if projected && !["read.place","borrow.place"].contains (line.words.headD "") then
          let bad := op.foldOperands none (fun found role i =>
            if (role matches .write | .update | .take) && FieldProjection.isActual (operands.slot i).name then
              some (operands.slot i).name else found) (fun f _ => f)
          if let some field := bad then throw s!"{line.location}: {field} is read-only"
      code := code.push ins
    let (placed, graph) := PlaceOperands.lower prepared.places bodyCalls d code
    return (placed, graph, body)
  let mut withoutErr := Std.HashSet.ofList ((imports.members.filter (·.withoutRefusal)).map (·.signature.name))
  for result in resolved do
    if let .ok (decl, code, _) := result then
      -- Shared package declarations promise both continuations; callers can
      -- retain their checked frame when another implementation takes either.
      if decl.fixedExit code then
        withoutErr := withoutErr.insert decl.name
  withoutErr := methods.fixedExits withoutErr
  let resolved := resolved.map fun result => result.map fun (decl,code,body) =>
    let (decl,code) := if decl.nativeLeaf.isSome || decl.isMethod then (decl,code) else
      LoanLiveness.elaborate callees withoutErr decl code
    let sparse := fun (v : Slot) => v.ty matches .slots _
    let needs := if decl.args.any sparse || decl.locals.any sparse then CallFrame.demands code else []
    (decl,code,body,needs)
  -- A body used as typing evidence must belong to this admission unit.
  -- Optional optimizer summaries in an archive cannot strengthen its API.
  let framePlan := Thunk.mk fun _ =>
    let inputs := resolved.filterMap Except.toOption
    let byName := Std.HashMap.ofList (inputs.map fun (d,code,_,_) => (d.name,d,code))
    let lookup := fun name => byName[name]?.bind fun (d,code) => CallFrame.body? methods d code
    CallFrame.inferFrom lookup (inputs.flatMap fun (_,_,_,needs) => needs)
  let signatures := SSA.signatures p.procs
  let admit := fun (decl : Proc) (code : Array Instr) (body : Proc) (plan : CallFrame.Plan) => do
    if decl.nativeLeaf.isSome || decl.isMethod then return CheckedProc.ofCode decl code #[] #[] signatures
    let (unwind, occupied, implicitForgets) ← Check.flow p {body with body := decl.body} code withoutErr plan
    return {(CheckedProc.ofFrame decl code unwind occupied signatures) with implicitForgets}
  let mut procs := #[]
  let mut rows := #[]
  for (signature, result) in localBodies.zip resolved do
    let (decl,code,body,needs) ← result
    let plan := if needs.isEmpty then {} else framePlan.get
    if let some cache := memo then
      let used := CallFrame.projected plan needs
      let key := Admission.inputs p callees withoutErr decl body code used
      let old := cache.restore key signatures
      let proc ← cache.refine (← old.elim (admit decl code body plan) pure) withoutErr
      rows := rows.push ⟨⟨signature, proc, withoutErr.contains signature.name⟩, key, old.isSome⟩
      procs := procs.push proc
    else
      let q ← admit decl code body plan
      procs := procs.push {q with excludesExplicitFault := excludedFaults.contains decl.name}
  let checked := Methods.inheritPromises <| ByteLiterals.intern {
    records, procs := procs.toList ++ imports.members.map (·.checked),
    methods, residentEdits := residentEdits ++ imports.residents}
  let slices := if memo.isSome then (authored.map (·.interfaces scope)).getD [] else []
  return ⟨sourceScope,sourceMethods,checked,p.procs,
    (fun requirements => authored.elim requirements fun a => sourceRequirements a scope requirements),
    rows.toList,slices⟩

/-- Defaults and nominal implementations can introduce obligations at the selected type instance. -/
def MethodTable.preparesInstances (methods : MethodTable) : Bool :=
  methods.any fun (_, b) => b.hasDefault || !b.receivers.isEmpty || !b.families.isEmpty

def Admission.checkBindings (p : Program) (rechecking : Bool)
    (finish : ProcedureScope → MethodTable → Checked → (Unit → Requirements.Table) → List Admission.Row → List SliceInterface → α)
    (imports : Admission.Imports := {}) (memo : Option Admission.Memo := none)
    (excludedFaults : Std.HashSet String := {}) : Result α := do
  let unit ← Admission.prepareBindings p rechecking imports memo excludedFaults
  let checked := unit.checked
  let logicalInstances := checked.needsLogicalInstances
  let specialized := checked.methods.preparesInstances || logicalInstances
  finiteNativeInstantiations checked
  unless specialized do
    ScalarInputs.checkCalls checked unit.sources
    ScalarInputs.checkRequiredReadOnly checked
  let instances ← checked.methodInstances (visitOrdinary := logicalInstances)
  let (safety, instances) ← if specialized then do
    Requirements.checkInstances checked instances
    let (safety, visits, sources) ← AdmissionInstances.prepare checked instances unit.sources
    ScalarInputs.checkCalls safety sources
    ScalarInputs.checkRequiredReadOnly safety
    pure (safety, visits)
  else pure (checked, instances)
  let requirements ← Requirements.infer safety instances imports.requirements
  checkTables checked
  Capabilities.check checked
  return finish unit.sourceScope unit.sourceMethods checked (fun () => unit.project requirements) unit.rows unit.slices

/-- Package admission checks local bodies against independently admitted dependencies.
    Global method selection and requirement discharge still see the linked declarations. -/
def checkPackage (p : Program) (imports : Admission.Imports) (memo : Admission.Memo)
    (finish : Checked → Requirements.Table → List Admission.Row → List SliceInterface → α) : Result α :=
  Admission.checkBindings p false (fun _ _ checked rows localRows slices => finish checked (rows ()) localRows slices) imports (some memo)

/-- A source program earns all child bounds during exclusive-slice lowering. -/
def withCheckedBindings (p : Program) (finish : ProcedureScope → MethodTable → Checked → α) : Result α :=
  Admission.checkBindings p false fun scope methods checked _ _ _ => finish scope methods checked

/-- Declaration tools receive the requirements inferred during the same admission. -/
def withRequirements (p : Program) (finish : ProcedureScope → MethodTable → Checked → Requirements.Table → α) :
    Result α := Admission.checkBindings p false fun scope methods checked rows _ _ => finish scope methods checked (rows ())

/-- Concrete instances retain the certified bounds of the checked bodies from
    which their instructions were rebuilt. User input cannot construct an image. -/
def KeyLower.ConcreteImage.recheck (image : KeyLower.ConcreteImage) : Result Checked :=
  Admission.checkBindings image.program true (fun _ _ checked _ _ _ => checked) (excludedFaults := image.excludedFaults)

/-- Use the source name bindings and checked program from the same check. -/
def withChecked (p : Program) (finish : ProcedureScope → Checked → α) : Result α :=
  withCheckedBindings p fun scope _ checked => finish scope checked

/-- Check source programs before native specialization. Primitive move/failure
    semantics and explicitly declared foreign ABI/exit/no-unwind summaries
    are trusted; foreign declarations do not have a checked implementation. -/
def check (p : Program) : Result Checked := withChecked p fun _ checked => checked

end Vive.Core
